{-# OPTIONS --safe --without-K #-}

-- Tween, easing, connector and shape animations, to check the page evaluator against Agda
-- (`make test-anim-ref`).  `reference` is the JSON of `frameAt` (exact, in ℚ) at every quarter
-- tick of each animation: `{"t": time, "ds": [[tag, [numbers]]...]}`, read by tests/browser/anim-ref.mjs.

module Slides.Examples.AnimRef where

open import Data.List using (List; []; _∷_; map; _++_; concatMap)
open import Data.Bool using (if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _*_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ) renaming (_*_ to _*ℚ_)
import Data.Rational as ℚ
open import Data.String using (String)
open import Data.JSON.AST using (JSON; objectFromList; stringⱼ; arrayⱼ; nullⱼ)
open import Data.JSON.Print using (renderJSON)
open import Data.XML.Print using (renderXML)

open import Slides.Scalar.Model.Rat using (ratTime; ι)
open import Slides.Scalar.Time using (Time)
open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL
open import Slides.Deck.Anim
import Slides.Diagram.Syntax as D
open import Slides.Diagram.Geometry using (east; west)
open import Slides.Diagram.Draw using (Draw; rect; circle; ellipse; poly; line; arrow; label; path; Layout)
open import Slides.Backend.Animation using (qⱼ; natⱼ; qPrint)
open import Slides.Diagram.Print using (labelEl; classify)
open import Slides.Text using (lines)
open import Slides.Examples.Intro using (mover; counter)

slider : Anim
slider = tween Linear (ι 0) (ι 120) (ι 6)
  (D.beside (D.spacer now (lit 0)) (D.named "s" (D.rectangle 40 30 (fill "#c96"))))

-- a cubic Bézier ease-out
eased : Anim
eased = tween (Bezier 20 90 20 100) (ι 0) (ι 120) (ι 6)
  (D.beside (D.spacer now (lit 0)) (D.named "s" (D.rectangle 40 30 (fill "#c96"))))

stepper : Anim
stepper = tween Step (ι 0) (ι 50) (ι 4)
  (D.beside (D.spacer now (lit 0)) (D.framed 40 30 defaultStyle (txtL 16 "x_i^2" defaultStyle)))

-- three keys under one easing: out to 60, back to 20, on to 100
keys : Anim
keys = keyframes (Bezier 20 90 20 100) 0 ((4 , 60) ∷ (3 , 20) ∷ (5 , 100) ∷ [])
  (D.beside (D.spacer now 0) (D.rectangle 30 20 (fill "#69c")))

-- a diagram built up layer by layer: a box, then a disc placed in the frame, then a line of text
layered : Anim
layered = sequence (revealAt 120 60
  ( (0 , 0 , D.rectangle 100 40 (fill "#69c"))
  ∷ (70 , 10 , D.disc 12 (fill "#c96"))
  ∷ (10 , 45 , D.text (λ n → n) 100 12 "built up" defaultStyle)
  ∷ [] ))

-- labels the page writes itself: inline math, scripts, a line break, a line of one plain run
labels : Anim
labels = sequence (revealAt 200 80
  ( (0 , 0 , D.framed 200 40 defaultStyle (D.text (λ n → n) 100 16 "$\\alpha_i$ and x^{2n}\nsecond line " defaultStyle))
  ∷ (0 , 50 , D.framed 200 20 defaultStyle (D.text (λ n → n) 100 16 "plain" defaultStyle))
  ∷ [] ))

linked : Anim
linked = frame′ 2 (D.connect "a" east "b" west defaultStyle
           (D.beside (D.named "a" (D.rectangle (lit 20) (lit 20) defaultStyle))
                     (D.beside (D.spacer (lit 30) (lit 0)) (D.named "b" (D.disc (lit 10) defaultStyle)))))

-- an ellipse and, beside it, a polygon and a polyline, all moving with `now`
shapes : Anim
shapes = tween Linear (ι 0) (ι 20) (ι 4)
  (D.beside (D.ellipse (lit 10 ⊞ now) (lit 6) (fill "#c96"))
  (D.beside (D.polygon ((lit 0 , lit 0) ∷ (now ⊞ lit 20 , lit 0) ∷ (now , lit 30) ∷ []) defaultStyle)
            (D.polyline ((lit 0 , now) ∷ (lit 15 , lit 5 ⊞ now) ∷ (lit 30 , lit 25) ∷ (now ⊞ lit 40 , lit 8) ∷ []) defaultStyle)))

named-anims : List (String × Anim)
named-anims =
    ("shapes" , shapes) ∷ ("mover" , mover ∥ₛ counter) ∷ ("slider" , slider) ∷ ("eased" , eased) ∷ ("keys" , keys) ∷ ("layered" , layered) ∷ ("stepper" , stepper) ∷ ("linked" , linked) ∷ ("labels" , labels) ∷ []

animations : Talk
animations = do
  page "shapes" (animate "shapes" 60 100 shapes)
  page "mover" (  animate "mover" 60 100 (mover ∥ₛ counter))
  page "slider" ( animate "slider" 60 100 slider)
  page "eased" (  animate "eased" 60 100 eased)
  page "keys" (   animate "keys" 60 100 keys)
  page "layered" (animate "layered" 60 100 layered)
  page "stepper" (animate "stepper" 60 100 stepper)
  page "linked" ( animate "linked" 60 100 linked)
  page "labels" ( animate "labels" 60 100 labels)

------------------------------------------------------------------------
-- The reference frames

private
  half : ℚ → JSON
  half x = qⱼ (ℚ.½ *ℚ x)

  nums : List JSON → JSON
  nums = arrayⱼ

  cmd : String → List JSON → JSON
  cmd t xs = arrayⱼ (stringⱼ t ∷ nums xs ∷ [])

  pointsⱼ : List (ℚ × ℚ) → List JSON
  pointsⱼ []             = []
  pointsⱼ ((x , y) ∷ ps) = half x ∷ half y ∷ pointsⱼ ps

  drawⱼ : Draw ℚ → List JSON
  drawⱼ (rect x y w h _)    = cmd "rect" (half x ∷ half y ∷ qⱼ w ∷ qⱼ h ∷ []) ∷ []
  drawⱼ (circle x y r _)    = cmd "circle" (half x ∷ half y ∷ qⱼ r ∷ []) ∷ []
  drawⱼ (ellipse x y a b _) = cmd "ellipse" (half x ∷ half y ∷ qⱼ a ∷ qⱼ b ∷ []) ∷ []
  drawⱼ (poly c ps _)       = cmd (if c then "polygon" else "polyline") (pointsⱼ ps) ∷ []
  drawⱼ (line a b c d _)    = cmd "line" (half a ∷ half b ∷ half c ∷ half d ∷ []) ∷ []
  drawⱼ (arrow a b c d _)   = cmd "line" (half a ∷ half b ∷ half c ∷ half d ∷ []) ∷ []
  drawⱼ (label x y n t s)   =
    arrayⱼ (stringⱼ "text" ∷ nums (half x ∷ half y ∷ [])
            ∷ stringⱼ (renderXML (labelEl qPrint x y n s (classify (lines t)))) ∷ []) ∷ []
  drawⱼ (path _ _ _ _)      = []


  layoutⱼ : Maybe (Layout ℚ) → JSON
  layoutⱼ nothing  = nullⱼ
  layoutⱼ (just l) = arrayⱼ (concatMap drawⱼ (Layout.draws l))

  at : Anim → ℕ → JSON
  at a k = objectFromList (("t" , qⱼ t) ∷ ("ds" , layoutⱼ (frameAt a t)) ∷ [])
    where t = ι k *ℚ ℚ.½ *ℚ ℚ.½

  upto : Anim → ℕ → List JSON
  upto a zero    = at a zero ∷ []
  upto a (suc n) = upto a n ++ at a (suc n) ∷ []

  ticks : Anim → ℕ
  ticks a = 4 * suc (Time.floor ratTime (duration a))

reference : String
reference = renderJSON (objectFromList (map (λ p → proj₁ p , arrayⱼ (upto (proj₂ p) (ticks (proj₂ p)))) named-anims))
