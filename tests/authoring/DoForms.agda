{-# OPTIONS --safe --without-K #-}

-- The `do` forms of the authoring vocabulary are the list forms: each check is by `refl`.

module DoForms where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.List.Base using (map)

open import Slides.Prelude
open import Slides.Math.Names using (θ)

-- a string or `md` alone on a line is a paragraph in a body, a bullet in `bullets`
_ : (do "left"; md "a *b* %m" θ) ≡ (do paragraph "left"; paragraph (md "a *b* %m" θ))
_ = refl

_ : (bullets do "a"; md "b %m" θ; "c") ≡ bullets ("a" ∷ md "b %m" θ ∷ "c" ∷ [])
_ = refl

_ : incremental (do "a"; "b") ≡ incremental ("a" ∷ "b" ∷ [])
_ = refl

_ : numbered (do "a"; "b") ≡ numbered ("a" ∷ "b" ∷ [])
_ = refl

_ : (bullets do "one") ≡ bullets ("one" ∷ [])
_ = refl

-- the list forms still take `∷`, and each line is a `leaf`
_ : (bullets do "a"; "b") ≡ bullets (map leaf (("a" ∷ []) ∷ ("b" ∷ []) ∷ []))
_ = refl

-- sub-bullets, at one and two levels
_ : (bullets do item "a" do "b"; "c") ≡ bullets (bullet "a" ("b" ∷ "c" ∷ []) ∷ [])
_ = refl

_ : (bullets do
       item "a" do
         "b"
         item (md "c %m" θ) do
           "d"
       "e")
  ≡ bullets (bullet "a" ("b" ∷ bullet (md "c %m" θ) ("d" ∷ []) ∷ []) ∷ "e" ∷ [])
_ = refl

_ : (numbered do itemNumbered "a" do "b") ≡ numbered (orderedBullet "a" ("b" ∷ []) ∷ [])
_ = refl

-- an act per line
_ : ∀ a b → (do act a; act b) ≡ a ∷ b ∷ []
_ = λ a b → refl

_ : (bullets do md "see [here](u)") ≡ bullets (leaf (text "see " ∷ link "u" "here" ∷ []) ∷ [])
_ = refl

-- nested in layout, with no parentheses
new old : Talk
new = do
  page "Title" do
    columns do
      "left"
      column
      bullets do
        md "a target %m" θ
        "background"
    pause
    classed "callout" do
      "the goal"

old = page "Title" (do
  columns (do
    paragraph "left"
    column
    bullets (md "a target %m" θ ∷ "background" ∷ []))
  pause
  classed "callout" (paragraph "the goal"))

_ : new ≡ old
_ = refl
