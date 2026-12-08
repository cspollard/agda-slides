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
    stroke fill cls ident dash anchor rotate : Maybe String
    strokeWidth rx opacity                   : Maybe ℕ   -- opacity in percent; rx a rectangle's corner
    -- `cls`: CSS class; `ident`: element id (unique in the deck); `dash`: stroke-dasharray;
    -- `anchor`: text-anchor of a label (start, middle, end); `rotate`: degrees around the label's point

defaultStyle : Style
defaultStyle = mkStyle nothing nothing nothing nothing nothing nothing nothing nothing nothing nothing

stroked filled withClass withId dashed anchored rotated : String → Style → Style
stroked c s  = record s { stroke = just c }
filled c s   = record s { fill = just c }
withClass c s = record s { cls = just c }
withId i s   = record s { ident = just i }
dashed d s   = record s { dash = just d }
anchored a s = record s { anchor = just a }
rotated r s  = record s { rotate = just r }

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
mkStyle a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⋄ mkStyle b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 =
  mkStyle (b1 <∣> a1) (b2 <∣> a2) (b3 <∣> a3) (b4 <∣> a4) (b5 <∣> a5) (b6 <∣> a6) (b7 <∣> a7) (b8 <∣> a8) (b9 <∣> a9) (b10 <∣> a10)

stroke fill cls ident dashes anchor : String → Style
stroke c = stroked c defaultStyle
fill   c = filled c defaultStyle
cls    c = withClass c defaultStyle
ident  c = withId c defaultStyle
dashes  c = dashed c defaultStyle
anchor c = anchored c defaultStyle

private
  mk≡ : ∀ {a1 a1′ a2 a2′ a3 a3′ a4 a4′ a5 a5′ a6 a6′ a7 a7′ a8 a8′ a9 a9′ a10 a10′} →
        a1 ≡ a1′ → a2 ≡ a2′ → a3 ≡ a3′ → a4 ≡ a4′ → a5 ≡ a5′ → a6 ≡ a6′ → a7 ≡ a7′ → a8 ≡ a8′ → a9 ≡ a9′ → a10 ≡ a10′ →
        mkStyle a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ≡ mkStyle a1′ a2′ a3′ a4′ a5′ a6′ a7′ a8′ a9′ a10′
  mk≡ refl refl refl refl refl refl refl refl refl refl = refl

⋄-idˡ : ∀ s → defaultStyle ⋄ s ≡ s
⋄-idˡ (mkStyle a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) =
  mk≡ (<∣>-identityʳ a1) (<∣>-identityʳ a2) (<∣>-identityʳ a3) (<∣>-identityʳ a4) (<∣>-identityʳ a5) (<∣>-identityʳ a6) (<∣>-identityʳ a7) (<∣>-identityʳ a8) (<∣>-identityʳ a9) (<∣>-identityʳ a10)

⋄-idʳ : ∀ s → s ⋄ defaultStyle ≡ s
⋄-idʳ s = refl

⋄-assoc : ∀ s t u → (s ⋄ t) ⋄ u ≡ s ⋄ (t ⋄ u)
⋄-assoc (mkStyle a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (mkStyle b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) (mkStyle c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) =
  mk≡ (sym (<∣>-assoc c1 b1 a1)) (sym (<∣>-assoc c2 b2 a2)) (sym (<∣>-assoc c3 b3 a3)) (sym (<∣>-assoc c4 b4 a4)) (sym (<∣>-assoc c5 b5 a5)) (sym (<∣>-assoc c6 b6 a6)) (sym (<∣>-assoc c7 b7 a7)) (sym (<∣>-assoc c8 b8 a8)) (sym (<∣>-assoc c9 b9 a9)) (sym (<∣>-assoc c10 b10 a10))
