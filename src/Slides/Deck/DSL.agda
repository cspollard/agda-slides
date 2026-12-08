{-# OPTIONS --safe --without-K #-}

-- The authoring vocabulary: smart constructors over the free monoids `Body` and `Talk`.
--
--   demo = slide (do heading 1 "Title"
--                    pause
--                    bullets ("and" ∷ "more" ∷ []))
--
-- Both are lists, so `_>>_` is list append and `do` needs no instances; the monoid laws are
-- `Data.List.Properties`, the pause convention across `_>>_` is `chunks-++`.  Containers hold
-- bodies, so `pause` works inside a column or a box.  `Checked R` makes `figure` and `cite` fail to typecheck
-- (an unsolved meta naming the resource) unless declared in `Resources`.

module Slides.Deck.DSL where

open import Data.Bool.Base using (true; false; Bool; T)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.NonEmpty using (List⁺; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; proj₁)
open import Data.String using (String; _==_)
open import Data.Unit.Base using (⊤)

open import Slides.Deck.Literals public
open import Slides.Text.Md using (md) public
open import Slides.Math using (Math)
open import Slides.Deck.Content hiding (cite; plain; heading; paragraph; bullets; code; displayMath; figure; notes; table;
                                       references; diagram; script; mount; columns; box; fragment; classed; placed)
open import Slides.Deck.Content using (Inline; Text; Flow; Block; text; codeSpan; emph; strong; inlineMath; link) public
import Slides.Deck.Content as C
open import Slides.Deck.Syntax using (Item; Body; block; mkSlide; flowOf)
open import Slides.Deck.Syntax using (Body) public
open import Data.Unit using (tt) public
import Slides.Deck.Syntax as S
open import Slides.Deck.Talk
open import Slides.Deck.Talk using (Talk; Look; _&_; _⊳_) public
open import Slides.Diagram.Syntax using (Dia)
open import Slides.Deck.Anim using (Anim; bothScene; uniform?; rests)

-- `do`-notation

infixl 1 _>>_
_>>_ : ∀ {A : Set} → List A → List A → List A
_>>_ = _++_

-- text from runs, one after the other: `"a " ⊕ emph "b" ⊕ " c"` (the left is a `Text`, each right an
-- `Inline`; string literals are both).  `md` (`Slides.Text.Md`) reads markup from one string.
infixl 5 _⊕_
_⊕_ : Text → Inline → Text
t ⊕ i = t ++ i ∷ []

plain : String → Text
plain s = text s ∷ []

data Missing (kind name : String) : Set where

Found : Bool → String → String → Set
Found true  _    _    = ⊤
Found false kind name = Missing kind name

-- The commands.  A container (`columns`, `box`, `fragment`, ...) holds `Body`s, so `pause` works
-- inside it: the pause hides the rest of that body only, one step each, in document order
-- (`Slides.Deck.Syntax.flowOf`).

private
  one : Block → Body
  one b = block b ∷ []

heading : ℕ → Text → Body
heading n t = one (C.heading n t)
paragraph : Text → Body
paragraph t = one (C.paragraph t)
bullets incremental : List Text → Body
bullets xs = one (C.bullets false xs)
incremental xs = one (C.bullets true xs)
nested : Bool → List C.Bullet → Body
nested b is = one (C.bulletTree b is)
code : (language source : String) → Body
code l s = one (C.code l s)
displayMath : Math → Body
displayMath m = one (C.displayMath m)
figureUnchecked : String → Text → Body
figureUnchecked s c = one (C.figure s nothing c)
-- … at a width, in percent of the slide's content width
figureWidthUnchecked : String → ℕ → Text → Body
figureWidthUnchecked s w c = one (C.figure s (just w) c)
notes : Text → Body
notes t = one (C.notes t)
table : List Text → List (List Text) → Body
table h r = one (C.table h r)
diagram : String → ℕ → Dia ℕ → Body
diagram n p d = one (C.diagram n p d)
-- an animation of one act; `animateActs` has several, each reveal step playing the next
animate : String → ℕ → ℕ → Anim → Body
animate n p ms a = one (C.animation n p ms (a ∷ []))
animateActs : String → ℕ → ℕ → List Anim → Body
animateActs n p ms as = one (C.animation n p ms as)
animateLoop : String → ℕ → ℕ → Anim → Body
animateLoop n p ms a = one (C.animationLoop n p ms a)
-- `animateBoth name percent ms period acts`: the acts of `animate` (one per reveal step) over
-- a loop of `period` phases; `acts φ` are the acts at phase φ, of equal lengths in every phase
animateBoth : (n : String) (p ms period : ℕ) (acts : ℕ → List Anim) →
              {ok : Found (uniform? period acts) "equal-length phases" n} → Body
animateBoth n p ms k as = one (C.animationBoth n p ms k (bothScene k as) (rests (as 0)))
script mount : String → Body
script js = one (C.script js)
mount i = one (C.mount i)
columns : List Body → Body
columns cs = one (C.columns (map flowOf cs))
box : Text → Body → Body
box t b = one (C.box t (flowOf b))
fragment : Body → Body
fragment b = one (C.fragment nothing (flowOf b))
fragmentWith : String → Body → Body
fragmentWith s b = one (C.fragment (just s) (flowOf b))
classed : String → Body → Body
classed c b = one (C.classed c (flowOf b))
placed : ℕ → ℕ → ℕ → ℕ → Body → Body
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

-- a vertical stack: the first slide, then those below it
stack : Body → List Body → Talk
stack b bs = vstack plainLook (mkSlide nothing b ∷ map (mkSlide nothing) bs) ∷ []

-- Components

titled : Text → Body → Body
titled t b = heading 2 t >> b

withNotes : Text → Body → Body
withNotes n b = b >> notes n

titleBody : (title subtitle author : Text) → Body
titleBody t s a = heading 1 t >> paragraph s >> paragraph a

bulletBody incrementalBody : Text → List Text → Body
bulletBody t xs = titled t (bullets xs)
incrementalBody t xs = titled t (incremental xs)

twoColumn : Text → Body → Body → Body
twoColumn t l r = titled t (columns (l ∷ r ∷ []))

resultsTable : Text → List Text → List (List Text) → Body
resultsTable t h rows = titled t (table h rows)

sectionSlide : Text → Talk
sectionSlide t = background "#1b1b2f" ⊳ slide (heading 1 t)

titleSlide : (title subtitle author : Text) → Talk
titleSlide t s a = slide (titleBody t s a)

-- Resources a talk refers to, checked when it typechecks

record Resources : Set where
  field
    figures    : List String                  -- image files the talk may include
    references : List (String × Text)         -- bibliography: key and entry

open Resources public

module Checked (R : Resources) where
  private declared = λ (x : String) (xs : List String) → any (x ==_) xs

  figure : (src : String) {ok : Found (declared src (figures R)) "figure" src} → Text → Body
  figure src c = figureUnchecked src c

  -- … at a width, in percent of the slide's content width: `figureWidth "plot.png" 60 "caption"`
  figureWidth : (src : String) {ok : Found (declared src (figures R)) "figure" src} → ℕ → Text → Body
  figureWidth src w c = figureWidthUnchecked src w c

  bibliography : Body
  bibliography = one (C.references (references R))

  cite : (key : String) {ok : Found (declared key (map proj₁ (references R))) "reference" key} → Inline
  cite key = C.cite key
