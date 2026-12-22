{-# OPTIONS --safe --without-K #-}

-- Overloaded literals for authoring: a string at `Text` or `Inline` is plain text, at `Math` an
-- identifier, at `Body` a paragraph and at `List Text` one item; a number at `Math` is `num`, at an
-- animation term `Sc` a constant (`lit`).  The one place instances appear (Agda's literal
-- overloading is instance resolution); the core never uses them.  Import it, or `Slides.Deck.DSL`,
-- once per module, and not with `Data.String.Literals` or `Data.Nat.Literals`.

module Slides.Deck.Literals where

open import Agda.Builtin.FromNat using (Number; fromNat) public
open import Agda.Builtin.FromString using (IsString; fromString) public
open import Data.List.Base using (List; _∷_; [])
open import Data.String.Base using (String)
open import Data.Unit using (⊤) public
import Data.String.Literals
import Data.Nat.Literals
open import Data.Nat.Base using (ℕ)

open import Slides.Deck.Content using (Inline; Text; text; paragraph)
open import Slides.Deck.Syntax using (Body; block)
open import Slides.Math using (Math; var; num)
open import Slides.Deck.Anim using (Sc; lit)

-- What a text is where it stands alone: itself, a paragraph of a body, an item of a list of texts.
-- With it a line of a `do` block is a string literal or an `md` (`Slides.Deck.DSL`), in a slide and
-- in `bullets` alike.  The expected type picks the instance; the three types do not overlap.
record Prose (R : Set) : Set where
  field prose : Text → R

open Prose {{...}} public

instance
  proseText : Prose Text
  proseText = record { prose = λ t → t }

  proseBody : Prose Body
  proseBody = record { prose = λ t → block (paragraph t) ∷ [] }

  proseItems : Prose (List Text)
  proseItems = record { prose = λ t → t ∷ [] }

  isStringBody : IsString Body
  isStringBody = record { Constraint = λ _ → ⊤ ; fromString = λ s → prose (text s ∷ []) }

  isStringItems : IsString (List Text)
  isStringItems = record { Constraint = λ _ → ⊤ ; fromString = λ s → prose (text s ∷ []) }

  isStringString : IsString String
  isStringString = Data.String.Literals.isString

  numberNat : Number ℕ
  numberNat = Data.Nat.Literals.number

  isStringInline : IsString Inline
  isStringInline = record { Constraint = λ _ → ⊤ ; fromString = λ s → text s }

  isStringText : IsString Text
  isStringText = record { Constraint = λ _ → ⊤ ; fromString = λ s → text s ∷ [] }

  isStringMath : IsString Math
  isStringMath = record { Constraint = λ _ → ⊤ ; fromString = λ s → var s }

  numberMath : Number Math
  numberMath = record { Constraint = λ _ → ⊤ ; fromNat = λ n → num n }

  -- a number in an animation leaf is a constant term: `rectangle 40 30 …`, no `lit`
  numberSc : Number Sc
  numberSc = record { Constraint = λ _ → ⊤ ; fromNat = λ n → lit n }
