{-# OPTIONS --safe --without-K #-}

-- The `do` forms of the authoring vocabulary are the list forms: each check is by `refl`.

module DoForms where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Slides.Prelude
open import Slides.Math.Names using (θ)

-- a string or `md` alone on a line is a paragraph in a body, an item in `bullets`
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
