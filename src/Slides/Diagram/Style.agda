{-# OPTIONS --safe --without-K #-}

-- How a drawing is styled: presentation attributes and hooks for stylesheets and scripts.
-- Colours are any CSS colour; unset means "the slide's text colour" for strokes and text and
-- no fill for shapes.  A style carries no coordinates, so it is untouched by a change of scalar.

module Slides.Diagram.Style where

open import Data.Maybe using (Maybe; just; nothing; _<∣>_)
open import Data.Maybe.Properties using (<∣>-identityʳ; <∣>-assoc)
open import Data.Nat using (ℕ)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

record Style : Set where
  constructor mkStyle
  field
    stroke fill cls ident dash anchor : Maybe String
    strokeWidth rx opacity            : Maybe ℕ   -- opacity in percent; rx a rectangle's corner
    -- `cls`: CSS class; `ident`: element id (unique in the deck); `dash`: stroke-dasharray;
    -- `anchor`: text-anchor of a label (start, middle, end)

defaultStyle : Style
defaultStyle = mkStyle nothing nothing nothing nothing nothing nothing nothing nothing nothing

stroked filled withClass withId dashed anchored : String → Style → Style
stroked c s  = record s { stroke = just c }
filled c s   = record s { fill = just c }
withClass c s = record s { cls = just c }
withId i s   = record s { ident = just i }
dashed d s   = record s { dash = just d }
anchored a s = record s { anchor = just a }

thick rounded faded : ℕ → Style → Style
thick n s   = record s { strokeWidth = just n }
rounded n s = record s { rx = just n }
faded n s   = record s { opacity = just n }

-- Styles as a monoid: `s ⋄ t` is `s` with every attribute `t` sets overridden (the later one wins,
-- as in a CSS cascade; compare `TextStyle` in `Slides.Text`), the unit `defaultStyle`.  Each
-- attribute is set by a one-line generator, so `fill "#69c" ⋄ thick 2` replaces
-- `thick 2 (filled "#69c" defaultStyle)`.
infixl 6 _⋄_
_⋄_ : Style → Style → Style
mkStyle a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ ⋄ mkStyle b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ =
  mkStyle (b₁ <∣> a₁) (b₂ <∣> a₂) (b₃ <∣> a₃) (b₄ <∣> a₄) (b₅ <∣> a₅)
          (b₆ <∣> a₆) (b₇ <∣> a₇) (b₈ <∣> a₈) (b₉ <∣> a₉)

stroke fill cls ident dashes anchor : String → Style
stroke c = stroked c defaultStyle
fill   c = filled c defaultStyle
cls    c = withClass c defaultStyle
ident  c = withId c defaultStyle
dashes  c = dashed c defaultStyle
anchor c = anchored c defaultStyle

private
  mk≡ : ∀ {a₁ a₁′ a₂ a₂′ a₃ a₃′ a₄ a₄′ a₅ a₅′ a₆ a₆′ a₇ a₇′ a₈ a₈′ a₉ a₉′} →
        a₁ ≡ a₁′ → a₂ ≡ a₂′ → a₃ ≡ a₃′ → a₄ ≡ a₄′ → a₅ ≡ a₅′ → a₆ ≡ a₆′ → a₇ ≡ a₇′ → a₈ ≡ a₈′ → a₉ ≡ a₉′ →
        mkStyle a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ ≡ mkStyle a₁′ a₂′ a₃′ a₄′ a₅′ a₆′ a₇′ a₈′ a₉′
  mk≡ refl refl refl refl refl refl refl refl refl = refl

⋄-idˡ : ∀ s → defaultStyle ⋄ s ≡ s
⋄-idˡ (mkStyle a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉) =
  mk≡ (<∣>-identityʳ a₁) (<∣>-identityʳ a₂) (<∣>-identityʳ a₃) (<∣>-identityʳ a₄) (<∣>-identityʳ a₅)
      (<∣>-identityʳ a₆) (<∣>-identityʳ a₇) (<∣>-identityʳ a₈) (<∣>-identityʳ a₉)

⋄-idʳ : ∀ s → s ⋄ defaultStyle ≡ s
⋄-idʳ s = refl

⋄-assoc : ∀ s t u → (s ⋄ t) ⋄ u ≡ s ⋄ (t ⋄ u)
⋄-assoc (mkStyle a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉) (mkStyle b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉) (mkStyle c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉) =
  mk≡ (sym (<∣>-assoc c₁ b₁ a₁)) (sym (<∣>-assoc c₂ b₂ a₂)) (sym (<∣>-assoc c₃ b₃ a₃))
      (sym (<∣>-assoc c₄ b₄ a₄)) (sym (<∣>-assoc c₅ b₅ a₅)) (sym (<∣>-assoc c₆ b₆ a₆))
      (sym (<∣>-assoc c₇ b₇ a₇)) (sym (<∣>-assoc c₈ b₈ a₈)) (sym (<∣>-assoc c₉ b₉ a₉))
