{-# OPTIONS --safe --without-K #-}

-- Content: the leaves of a slide.  A `Flow` is a list of `Block`s, the free monoid on them,
-- laid out by the browser; overlaying two leaves of a scene is `++`, all that
-- `Slides.Scene.Sample` asks of a leaf carrier.  Blocks nest (columns, boxes, fragments hold
-- flows), so folds recurse through `List` by mutual functions.
--
-- Meaning: a monoid homomorphism to lines of plain text.
--   `plain-++`   plain (xs ++ ys) ≡ plain xs ++ plain ys
--   `plain-flat` a flat bullet list reads as one "- " line per item
-- The HTML reading is the other homomorphism (`Slides.Backend.Render`).

module Slides.Deck.Content where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.String.Base using (String; intersperse; concat) renaming (_++_ to _++ˢ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
import Data.List.Properties as ListP

open import Slides.Math using (Math; toLaTeX)
open import Slides.Text public
open import Data.Rational using (ℚ)
open import Data.Vec.Base as Vec using (Vec)
open import Slides.Diagram.Syntax using (Dia)
open import Slides.Diagram.Draw using (Layout)
open import Slides.Scalar.Model.Rat using (ratSpace; ratTime; ratCoupling)
import Slides.Scene.Moving ratSpace ratTime ratCoupling as Mv

data ListKind : Set where
  unordered ordered : ListKind

-- a bullet with its sub-bullets (a rose tree); a flat list is a list of `leaf`s
data Bullet : Set where
  bulletWith : Text → ListKind → List Bullet → Bullet

bullet : Text → List Bullet → Bullet
bullet t cs = bulletWith t unordered cs

orderedBullet : Text → List Bullet → Bullet
orderedBullet t cs = bulletWith t ordered cs

leaf : Text → Bullet
leaf t = bullet t []

-- how a table row or column is marked: a closed type (not a CSS class string), so that rendering
-- one cannot add a fragment (`Slides.Backend.Render.Sane`); `hl` is the class `hl` on the row's `tr`
-- or on every cell of the column (`assets/slides.css`)
data Mark : Set where
  unmarked hl : Mark

data Block : Set where
  heading     : ℕ → Text → Block
  paragraph   : Text → Block
  bulletTree  : (incremental : Bool) → ListKind → List Bullet → Block
  code        : (language source : String) → Block
  displayMath : Math → Block
  -- an image file with a caption; the width is a percent of the slide's content width (none: the
  -- image's own size, as the stylesheet leaves it), as for `diagram` and `animation`
  figure      : (src : String) (width : Maybe ℕ) (caption : Text) → Block
  notes       : Text → Block
  table       : (header : List Text) (rows : List (List Text)) → Block
  -- a rectangular table, `n` columns by `m` rows (the indices are hidden, the types enforce the
  -- shape): the header, a mark for each column, and the rows, each with its own mark
  gridTable   : ∀ {m n} → Vec Text n → Vec Mark n → Vec (Mark × Vec Text n) m → Block
  references  : List (String × Text) → Block
  diagram     : (name : String) (percent : ℕ) → Dia ℕ → Block
  -- an animation: a name (unique in the deck), the displayed percent, milliseconds per tick, and
  -- its acts, one reveal step each: a step plays the next act (`Slides.Backend.Animation`)
  animation   : String → ℕ → ℕ → List Mv.Anim → Block
  -- an animation that loops while its slide is shown
  animationLoop : String → ℕ → ℕ → Mv.Anim → Block
  -- steps over a loop: `phases` copies of the acts one after the other, the loop cycling through
  -- the phases (one per tick) while the steps play within the current one; the rests are those of
  -- one phase (`Slides.Backend.Animation`, `animateBoth`)
  animationBoth : (name : String) (percent ms phases : ℕ) → Mv.Anim → (rests : List ℚ) → Block
  -- a laid-out drawing at rest (what an animation is lowered to by `Slides.Deck.Lower`)
  still       : String → ℕ → Layout ℚ → Block
  script      : String → Block       -- JavaScript run once when its slide is shown (`slide`)
  mount       : String → Block       -- an empty element with this id, for scripts
  columns     : List (List Block) → Block
  box         : Text → List Block → Block
  fragment    : Maybe String → List Block → Block   -- a reveal.js fragment (style class)
  classed     : String → List Block → Block         -- a division with CSS classes
  placed      : (x y w h : ℕ) → List Block → Block  -- percentages of the slide

Flow : Set
Flow = List Block

bullets : Bool → List Text → Block
bullets inc ts = bulletTree inc unordered (map leaf ts)

orderedBullets : Bool → List Text → Block
orderedBullets inc ts = bulletTree inc ordered (map leaf ts)

-- Plain text

-- a bullet is a line indented by its depth, then its sub-bullets
mutual
  plainBullet : String → ℕ → Bullet → List String
  plainBullet marker d (bulletWith t k cs) = indent d (marker ++ˢ plainT t) ∷ plainBullets k (suc d) cs
    where indent : ℕ → String → String
          indent zero    s = s
          indent (suc n) s = "  " ++ˢ indent n s

  plainBullets : ListKind → ℕ → List Bullet → List String
  plainBullets unordered d []       = []
  plainBullets unordered d (i ∷ is) = plainBullet "- " d i ++ plainBullets unordered d is
  plainBullets ordered   d is       = go 1 is
    where go : ℕ → List Bullet → List String
          go n []       = []
          go n (i ∷ js) = plainBullet (show n ++ˢ ". ") d i ++ go (suc n) js

plain-flat : ∀ ts → plainBullets unordered 0 (map leaf ts) ≡ map (λ t → "- " ++ˢ plainT t) ts
plain-flat []       = refl
plain-flat (t ∷ ts) = cong (_ ∷_) (plain-flat ts)

mutual
  plainB : Block → List String
  plainB (heading _ t)   = plainT t ∷ []
  plainB (paragraph t)   = plainT t ∷ []
  plainB (bulletTree _ k is) = plainBullets k 0 is
  plainB (code _ s)      = s ∷ []
  plainB (displayMath m) = toLaTeX m ∷ []
  plainB (figure _ _ c)  = plainT c ∷ []
  plainB (notes _)       = []
  plainB (table h rows)  = row h ∷ map row rows
    where row = λ cs → intersperse " | " (map plainT cs)
  plainB (gridTable h _ rows) = row (Vec.toList h) ∷ map (λ r → row (Vec.toList (proj₂ r))) (Vec.toList rows)
    where row = λ cs → intersperse " | " (map plainT cs)
  plainB (references rs) = map (λ r → plainT (proj₂ r)) rs
  plainB (diagram _ _ _) = []
  plainB (animation _ _ _ _) = []
  plainB (animationLoop _ _ _ _) = []
  plainB (animationBoth _ _ _ _ _ _) = []
  plainB (still _ _ _)   = []
  plainB (script _)      = []
  plainB (mount _)       = []
  plainB (columns cs)    = plains cs
  plainB (box _ f)       = plain f
  plainB (fragment _ f)  = plain f
  plainB (classed _ f)   = plain f
  plainB (placed _ _ _ _ f) = plain f

  plain : Flow → List String
  plain []       = []
  plain (b ∷ bs) = plainB b ++ plain bs

  plains : List Flow → List String
  plains []       = []
  plains (f ∷ fs) = plain f ++ plains fs

plain-++ : ∀ xs ys → plain (xs ++ ys) ≡ plain xs ++ plain ys
plain-++ []       ys = refl
plain-++ (b ∷ xs) ys = trans (cong (plainB b ++_) (plain-++ xs ys)) (sym (ListP.++-assoc (plainB b) (plain xs) (plain ys)))
