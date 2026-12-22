{-# OPTIONS --safe --without-K #-}

-- The authoring vocabulary: smart constructors over the free monoids `Body` and `Talk`.
--
--   demo = page "Title" do
--     "a paragraph"
--     pause
--     bullets do
--       "and"
--       md "*more*"
--     hcat 20 do                 -- a line that is not text, a block or a bullet takes the marker `•`
--       • node "a" 80 50 (txt 20 "x")
--       • node "b" 80 50 (txt 20 "y")
--
-- Both are lists, and so are the items of `bullets` and every list an author writes, so `_>>_` is list
-- append and `do` needs no instances; the monoid laws are `Data.List.Properties`, the pause convention across `_>>_` is `chunks-++`.  Containers hold
-- bodies, so `pause` works inside a column or a box.  `Checked R` makes `cite` fail to typecheck
-- (an unsolved meta naming the key) unless declared in `Resources`; figures are checked by `Driver`.

module Slides.Deck.DSL where

open import Data.Bool.Base using (true; false; Bool; T)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Maybe using (to-witness-T)
import Data.Maybe.Base as Maybe
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Vec.Base as Vec
open Vec using (Vec)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.String using (String; _==_)
open import Data.Unit.Base using (⊤)

open import Slides.Deck.Literals public
open import Slides.Text.Md using (mdText; tableLines) public
open import Slides.Text.Md using (mdWith; Fn; kinds; template)
open import Slides.Math using (Math)
open import Slides.Deck.Content hiding (cite; plain; heading; paragraph; code; displayMath; figure; notes; table;
                                       references; diagram; script; mount; columns; box; fragment; classed; placed)
open import Slides.Deck.Content using (Inline; Text; Flow; Block; ListKind; unordered; ordered; Bullet; bulletWith; bullet; orderedBullet; leaf;
                                       text; codeSpan; emph; strong; inlineMath; link; Tint; untinted; hl) public
import Slides.Deck.Content as C
open import Slides.Deck.Syntax using (Item; Body; block; mkSlide; flowOf; columnsOf)
open import Slides.Deck.Syntax using (Body) public
open import Data.Unit using (tt) public
import Slides.Deck.Syntax as S
open import Slides.Deck.Talk
open import Slides.Deck.Talk using (Talk; Look; _&_; _⊳_) public
open import Slides.Diagram.Syntax using (Dia)
open import Slides.Deck.Anim using (Anim; bothScene; uniform?; rests; revealLayers; revealAt)

-- `do`-notation

infixl 1 _>>_
_>>_ : ∀ {A : Set} → List A → List A → List A
_>>_ = _++_

-- one value as a line of a `do` block: `• a` is `a ∷ []`, so any list can be written line by line
-- (rows, edges, acts, layers, table lines).  Below the operators of a line (not `$`), so no
-- parentheses; texts, blocks and bullets are lists already and take none.
infix 2 •_
•_ : ∀ {A : Set} → A → List A
• a = a ∷ []

-- text from runs, one after the other: `"a " ⊕ emph "b" ⊕ " c"` (the left is a `Text`, each right an
-- `Inline`; string literals are both).  `md` (`Slides.Text.Md`) reads markup from one string.
infixl 5 _⊕_
_⊕_ : Text → Inline → Text
t ⊕ i = t ++ i ∷ []

-- markup from one string, as whatever stands there (`Prose`): a `Text`, a paragraph of a body or a
-- bullet; one argument per `%` hole
md : ∀ {R} {{_ : Prose R}} (s : String) → Fn R (kinds (template s) [])
md = mdWith prose

data Missing (kind name : String) : Set where

Found : Bool → String → String → Set
Found true  _    _    = ⊤
Found false kind name = Missing kind name

-- The commands.  A container (`columns`, `box`, `fragment`, ...) holds `Body`s, so `pause` works
-- inside it: the pause hides the rest of that body only, one step each, in document order
-- (`Slides.Deck.Syntax.flowOf`).

-- numbers that mean something (they are plain `ℕ`s, named for the signatures): a size in percent of the
-- slide's content width, and a tick of an animation in milliseconds
Percent Millis : Set
Percent = ℕ
Millis  = ℕ

private
  one : Block → Body
  one b = block b ∷ []

heading : ℕ → Text → Body
heading n t = one (C.heading n t)
paragraph : Text → Body
paragraph t = one (C.paragraph t)
-- lists: one bullet per line of a `do` block (a string, an `md`, or an `item` with its own block)
bullets incremental numbered numberedIncremental : List Bullet → Body
bullets is = one (C.bulletTree false unordered is)
incremental is = one (C.bulletTree true unordered is)
numbered is = one (C.bulletTree false ordered is)
numberedIncremental is = one (C.bulletTree true ordered is)
-- a bullet with sub-bullets, unordered or numbered: `item "text" do …`
item itemNumbered : Text → List Bullet → List Bullet
item t cs = bullet t cs ∷ []
itemNumbered t cs = orderedBullet t cs ∷ []
code : (language source : String) → Body
code l s = one (C.code l s)
displayMath : Math → Body
displayMath m = one (C.displayMath m)
figure : String → Text → Body
figure s c = one (C.figure s nothing c)
-- … at a width, in percent of the slide's content width; a figure is a file next to the deck, which
-- the driver checks when it writes it (`Slides.Deck.Resources`, `Slides.Driver`)
figureWidth : String → Percent → Text → Body
figureWidth s w c = one (C.figure s (just w) c)
notes : Text → Body
notes t = one (C.notes t)
-- Tables are rectangular: the lengths are types (`Vec`), so a row or column of the wrong length is a
-- type error, and each row or column carries a tint (`hl`).
--   table ("a" ∷ "b" ∷ []) (hlRow ("1" ∷ "2" ∷ []) ∷ plainRow ("3" ∷ "4" ∷ []) ∷ [])
--   tableFromColumns (plainCol "a" ("1" ∷ "3" ∷ []) ∷ hlCol "b" ("2" ∷ "4" ∷ []) ∷ [])
Row : ℕ → Set
Row n = Tint × Vec Text n
Column : ℕ → Set
Column m = Tint × Text × Vec Text m

plainRow hlRow : ∀ {n} → Vec Text n → Row n
plainRow cs = untinted , cs
hlRow cs    = hl , cs
plainCol hlCol : ∀ {m} → Text → Vec Text m → Column m
plainCol h cs = untinted , h , cs
hlCol h cs    = hl , h , cs

table : ∀ {m n} → Vec Text n → Vec (Row n) m → Body
table h rows = one (C.table h (Vec.replicate _ untinted) rows)

tableFromColumns : ∀ {m n} → Vec (Column m) n → Body
tableFromColumns cols =
  one (C.table (Vec.map (λ c → proj₁ (proj₂ c)) cols) (Vec.map proj₁ cols)
               (Vec.map (λ cs → untinted , cs) (Vec.transpose (Vec.map (λ c → proj₂ (proj₂ c)) cols))))

-- the header and rows of lines read as a table: nothing if a row's length differs from the header's
private
  sized : ∀ {A : Set} n → List A → Maybe (Vec A n)
  sized zero    []       = just Vec.[]
  sized (suc n) (x ∷ xs) = Maybe.map (x Vec.∷_) (sized n xs)
  sized _       _        = nothing

  sizedAll : ∀ n → List (List String) → Maybe (List (Vec String n))
  sizedAll n []       = just []
  sizedAll n (r ∷ rs) = Maybe.zipWith _∷_ (sized n r) (sizedAll n rs)

  shape : List (List String) → Maybe (Σ[ n ∈ ℕ ] (Vec String n × List (Vec String n)))
  shape []       = nothing
  shape (h ∷ rs) = Maybe.map (λ rows → length h , Vec.fromList h , rows) (sizedAll (length h) rs)

-- a table from lines of `|`-separated cells, the first the header: `pipeTable ("a | b" ∷ "1 | *2*" ∷ [])`;
-- a cell is read like `md` (without holes); outer bars and a `|---|` line are allowed (`Md.tableLines`).
-- A row with more or fewer cells than the header does not typecheck.
pipeTable : (ls : List String) {rectangular : T (is-just (shape (tableLines ls)))} → Body
pipeTable ls {rectangular} with to-witness-T (shape (tableLines ls)) rectangular
... | n , h , rows = table (Vec.map mdText h) (Vec.map (λ r → plainRow (Vec.map mdText r)) (Vec.fromList rows))
diagram : String → Percent → Dia ℕ → Body
diagram n p d = one (C.diagram n p d)
-- an animation of one act; `animateActs` has several, each reveal step playing the next:
-- `animateActs "name" 40 100 do` with one `• …` per line, or a list of them
animate : String → Percent → Millis → Anim → Body
animate n p ms a = one (C.animation n p ms (a ∷ []))
animateActs : String → Percent → Millis → List Anim → Body
animateActs n p ms as = one (C.animation n p ms as)
animateLoop : String → Percent → Millis → Anim → Body
animateLoop n p ms a = one (C.animationLoop n p ms a)
-- `animateBoth name percent ms period acts`: the acts of `animate` (one per reveal step) over
-- a loop of `period` phases; `acts φ` are the acts at phase φ, of equal lengths in every phase
animateBoth : (n : String) (p : Percent) (ms : Millis) (period : ℕ) (acts : ℕ → List Anim) →
              {ok : Found (uniform? period acts) "equal-length phases" n} → Body
animateBoth n p ms k as = one (C.animationBoth n p ms k (bothScene k as) (rests (as 0)))
-- a diagram built up layer by layer, one reveal step each (`revealAt`): `(x , y , layer)` is placed at
-- `(x , y)` of a `w × h` frame, later layers over earlier ones
diagramSteps : String → Percent → (w h : ℕ) → List (ℕ × ℕ × Dia ℕ) → Body
diagramSteps n p w h ls = animateActs n p 100 (revealAt w h ls)
-- columns: the bodies between `column`s, `columns do …left…; column; …right…`; `columnList` takes
-- them as a list (for columns computed from data).  A `column` outside `columns` does nothing.
columnList : List Body → Body
columnList cs = one (C.columns (map flowOf cs))

columns : Body → Body
columns b = columnList (toList (columnsOf b))

column : Body
column = S.column ∷ []
box : Text → Body → Body
box t b = one (C.box t (flowOf b))
fragment : Body → Body
fragment b = one (C.fragment nothing (flowOf b))
fragmentWith : String → Body → Body
fragmentWith s b = one (C.fragment (just s) (flowOf b))
classed : String → Body → Body
classed c b = one (C.classed c (flowOf b))
placed : (x y w h : Percent) → Body → Body
placed x y w h b = one (C.placed x y w h (flowOf b))

-- everything from here on in the body appears step by step
pause : Body
pause = S.pause ∷ []

-- Slides

-- the options of a slide; combine with `_&_` (the later wins) and apply with `_⊳_`:
--   background "#1b3a4b" & transition "zoom" ⊳ slide body
-- `⊳` applies to a whole talk, so a section shares one background.  A part's own options win.
background transition label : String → Look
background c = look (just c) nothing nothing
transition t = look nothing (just t) nothing
label l      = look nothing nothing (just l)

slide : Body → Talk
slide b = solo plainLook (mkSlide nothing b) ∷ []

-- a slide that opens with a level-2 heading: `page "Title" do …`, a `Talk` like `slide` (so
-- `background "#222" ⊳ page "Title" body` works)
page : Text → Body → Talk
page t b = slide (heading 2 t >> b)

-- a vertical stack: the first slide, then those below it
stack : Body → List Body → Talk
stack b bs = vstack plainLook (mkSlide nothing b ∷ map (mkSlide nothing) bs) ∷ []

-- Components

withNotes : Text → Body → Body
withNotes n b = b >> notes n

sectionSlide : Text → Talk
sectionSlide t = background "#1b1b2f" ⊳ slide (heading 1 t)

titleSlide : (title subtitle author : Text) → Talk
titleSlide t s a = slide (do heading 1 t; paragraph s; paragraph a)

-- Resources a talk refers to: the bibliography, whose keys `cite` checks when the talk typechecks

record Resources : Set where
  field
    references : List (String × Text)         -- bibliography: key and entry

open Resources public

module Checked (R : Resources) where
  private declared = λ (x : String) (xs : List String) → any (x ==_) xs

  bibliography : Body
  bibliography = one (C.references (references R))

  cite : (key : String) {ok : Found (declared key (map proj₁ (references R))) "reference" key} → Inline
  cite key = C.cite key
