{-# OPTIONS --safe --without-K #-}

-- Authoring animations: an `Anim` is a scene (`Slides.Scene.Moving` at ℚ) whose leaves are
-- diagrams over scalar terms in one variable `now`, the value of the enclosing driver at the
-- leaf's local time (0 outside any).  `lit n` is a constant, `_⊞_`/`_⊟_` build terms, a driver
-- is a Coupling term (`move`, `tween`), `a ⨾ b` is b after a, `a ∥ₛ b` together.  Leaves use
-- `Slides.Diagram.Syntax` unchanged: `rectangle (lit 40) (lit 30) style`.
-- Also: acts in `sequence`, their `rests`, and the still frames `Slides.Deck.Lower` ships
-- (`layoutAt`, `lastTick`).

module Slides.Deck.Anim where

open import Data.Fin using (zero; suc)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; _∸_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Rational using (ℚ)
open import Data.Sum.Base using (inj₁)
open import Data.Product.Base using (_,_; _×_)
open import Data.String.Base using (String)
open import Data.List.Base using (List; []; _∷_; map; upTo)
open import Data.Bool.ListAction using (all)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Nullary.Decidable using (⌊_⌋)
import Data.Rational.Properties as ℚP
import Data.Rational as ℚ
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Slides.Diagram.Draw using (Layout; mkLayout)
open import Slides.Scalar.Time using (Time)
open import Data.Container.FreeMonad using (pure; impure)

open import Container.Pick using (pick2)
open import Slides.Scalar.Model.Rat using (ratSpace; ratTime; ratCoupling; ι; ratEase; ratRatio) public
open import Slides.Scalar.Space using (Plus; Minus; Max; Lt; Pct)
open import Slides.Scalar.Coupling using (Easing; Linear; Step; StepStart; Bezier) public
open import Slides.Scene.Moving ratSpace ratTime ratCoupling public
-- the scene's parallel composition is `_∥ₛ_`, so that `_∥_` stays `beside` of `Diagram.Convenience`
open import Slides.Scene.Syntax using (hold; delay; _⨾_; drive; repeat) public
open import Slides.Scene.Syntax using () renaming (_∥_ to _∥ₛ_) public
open import Slides.Diagram.Style using (Style; defaultStyle; stroked; filled; withId; withClass; rounded; _⋄_; fill; stroke; cls; ident; dashes; anchor) public
import Slides.Diagram.Syntax as D

lit : ℕ → Sc
lit n = pure (just (ι n))

litQ : ℚ → Sc
litQ q = pure (just q)

now : Sc
now = pure nothing

infixl 6 _⊞_ _⊟_
_⊞_ _⊟_ : Sc → Sc → Sc
a ⊞ b = impure (inj₁ Plus , pick2 a b)
a ⊟ b = impure (inj₁ Minus , pick2 a b)

-- `ifle a b x y`: `x` if `a ≤ b`, else `y`; `pctOf p x`: p percent of `x`
ifle : Sc → Sc → Sc → Sc → Sc
ifle a b x y = impure (inj₁ Lt , λ { zero → a ; (suc zero) → b ; (suc (suc zero)) → x ; (suc (suc (suc zero))) → y })

pctOf : ℕ → Sc → Sc
pctOf p x = impure (inj₁ (Pct p) , λ _ → x)

-- shown for `d` ticks
frame′ : ℕ → Leaf → Anim
frame′ d l = hold (ι d) (pure l)

-- a line of text as a leaf
txtL : ℕ → String → Style → Leaf
txtL size t = D.text lit 100 size t

-- Acts and frame lists as scenes

-- a leaf from a static diagram over ℕ
liftDia : D.Dia ℕ → Leaf
liftDia = D.mapDia lit

-- nothing, for no time
idle : Anim
idle = hold (ι 0) (pure (D.spacer (lit 0) (lit 0)))

-- acts one after the other (the empty list is `idle`)
sequence : List Anim → Anim
sequence []       = idle
sequence (a ∷ []) = a
sequence (a ∷ as) = a ⨾ sequence as

-- the cumulative durations of acts: the rests of the reveal steps
rests : List Anim → List ℚ
rests = go (ι 0)
  where go : ℚ → List Anim → List ℚ
        go t []       = []
        go t (x ∷ xs) = let t′ = t ℚ.+ duration x in t′ ∷ go t′ xs

-- a list of static frames, one tick each
frames : List (D.Dia ℕ) → Anim
frames ds = sequence (map (λ d → frame′ 1 (liftDia d)) ds)

-- a flip book: `ticks` one-tick frames of `f` at the eased progress `k / ticks`, `k = 0 … ticks - 1`
flipTween : ℕ → Easing → (ℚ → D.Dia ℕ) → Anim
flipTween ticks e f = frames (map (λ k → f (ratEase e (ratRatio (ι k) (ι ticks)))) (upTo ticks))

-- steps over a loop: `period` phases, each the acts `acts φ` in sequence, end to end; the rests
-- are those of phase 0 and every phase must have the same (`uniform?`, checked where it is used)
bothScene : ℕ → (ℕ → List Anim) → Anim
bothScene period acts = sequence (map (λ φ → sequence (acts φ)) (upTo period))

private
  sameRests : List ℚ → List ℚ → Bool
  sameRests []       []       = true
  sameRests (a ∷ as) (b ∷ bs) = ⌊ a ℚP.≟ b ⌋ ∧ sameRests as bs
  sameRests _        _        = false

uniform? : ℕ → (ℕ → List Anim) → Bool
uniform? period acts = all (λ φ → sameRests (rests (acts φ)) (rests (acts 0))) (upTo period)

-- the frame at a whole tick, empty when nothing is shown
layoutAt : Anim → ℕ → Layout ℚ
layoutAt a n with frame a n
... | nothing = mkLayout (ι 0) (ι 0) [] []
... | just l  = l

-- the last whole tick at which an act ending at the instant `q` is still shown
lastTick : ℚ → ℕ
lastTick q = if q ℚ.≤ᵇ ι (Time.floor ratTime q) then Time.floor ratTime q ∸ 1 else Time.floor ratTime q

-- the length of acts in sequence, and the instant zero
totalDuration : List Anim → ℚ
totalDuration as = duration (sequence as)

zeroQ : ℚ
zeroQ = ι 0

-- Reveal a diagram layer by layer, as `Slides.Plot.Anim.reveal` does for plots: act `k` (one reveal step
-- each) shows the first `k` layers, later ones over earlier ones, in a frame `w × h` that they are placed
-- in (`place` a layer to put it somewhere; a layer of another size is at the frame's corner).
revealLayers : ℕ → ℕ → List (D.Dia ℕ) → List Anim
revealLayers w h = go (D.spacer w h)
  where go : D.Dia ℕ → List (D.Dia ℕ) → List Anim
        go acc []       = []
        go acc (d ∷ ds) = let acc′ = D.overlay w h acc d in frame′ 1 (liftDia acc′) ∷ go acc′ ds

-- … with each layer given where it goes: `(x , y , layer)` is placed at `(x , y)` in the frame, so the frame
-- size is stated once
revealAt : ℕ → ℕ → List (ℕ × ℕ × D.Dia ℕ) → List Anim
revealAt w h ls = revealLayers w h (map (λ { (x , y , d) → D.place w h x y d }) ls)

-- Keyframes: one parameter (`now`) going through values, each stretch under the same easing.
-- `keyframes e x₀ ((d₁ , x₁) ∷ (d₂ , x₂) ∷ …) leaf` goes from `x₀` to `x₁` over `d₁` ticks, then to
-- `x₂` over `d₂`, ...; the leaf reads the parameter as `now`.  It is `tween`s in `sequence`, so one
-- key is the tween itself and no keys is `idle`; the laws of `tween` and `sequence` apply.
keyframes : Easing → ℕ → List (ℕ × ℕ) → Leaf → Anim
keyframes e x₀ ks l = sequence (go x₀ ks)
  where go : ℕ → List (ℕ × ℕ) → List Anim
        go x []              = []
        go x ((d , y) ∷ ks′) = tween e (ι x) (ι y) (ι d) l ∷ go y ks′
