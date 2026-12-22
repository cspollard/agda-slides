{-# OPTIONS --safe --without-K #-}

-- Data in.  Nothing in the core does IO: an executable reads the file (`Slides.Examples.PlotsDataMain`)
-- and hands the text to these pure functions, which give the numbers as ℚ, exactly (`1.25` is 5/4,
-- no floating point).
--
-- A line is fields separated by commas; a number is an optional sign, digits, and an optional
-- fraction (spaces are ignored).  Blank lines and lines starting with `#` are skipped, and so is
-- the first other line if it is a header: no field of it starts like a number.  Every other line
-- must be all numbers, or `rows` answers with its line number: an empty field or an exponent
-- (`1e-5`, not read) is an error, never a silently missing or shifted value.

module Slides.Plot.Csv where

open import Data.Bool using (Bool; true; false; not; _∨_; _∧_; if_then_else_)
open import Data.Bool.ListAction using (any; all)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Data.Char using (Char; _≟_)
open import Data.Sign as Sign using (Sign)
open import Data.Integer as ℤ using (ℤ; +_; -_)
open import Data.List using (List; []; _∷_; map; length; reverse; mapMaybe; filterᵇ)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as Maybe
open import Data.Nat as ℕ using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational as ℚ using (ℚ)
open import Data.String using (String; toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (does)

open import Data.CSS.Number using (CSSNumber; cssNumber; lexNumber)
open import Data.Number.Digits using (digitsToNat)
open import Slides.Plot.Data using (decimal)
open import Slides.Scalar.Model.Rat using (ι)

private
  is : Char → Char → Bool
  is a b = does (a ≟ b)

  -- the lexer of `parsnip` reads `digits [. digits]` (no exponent) as sign, integral, fraction digits
  value : CSSNumber → ℚ
  value (cssNumber sg i f) = signed sg (decimal (+ (i ℕ.* 10 ℕ.^ k ℕ.+ digitsToNat f)) k)
    where k = length f
          signed : Sign → ℚ → ℚ
          signed Sign.+ q = q
          signed Sign.- q = ℚ.- q

  whole : Sign → List Char → Maybe ℚ
  whole sg cs with lexNumber sg cs
  ... | just (n , []) = just (value n)
  ... | _             = nothing

  -- a whole field is one number
  signed : List Char → Maybe ℚ
  signed ('-' ∷ cs) = whole Sign.- cs
  signed ('+' ∷ cs) = whole Sign.+ cs
  signed cs         = whole Sign.+ cs

  number : List Char → Maybe ℚ
  number cs = signed (filterᵇ (λ c → not (is c ' ')) cs)

  row : List (List Char) → Maybe (List ℚ)
  row []       = just []
  row (f ∷ fs) with number f | row fs
  ... | just q | just qs = just (q ∷ qs)
  ... | _      | _       = nothing

private
  -- cut at every separator, keeping empty pieces
  cut : (Char → Bool) → List Char → List Char → List (List Char)
  cut sep acc []       = reverse acc ∷ []
  cut sep acc (c ∷ cs) = if sep c then reverse acc ∷ cut sep [] cs else cut sep (c ∷ acc) cs

  numeric : Char → Bool
  numeric c = any (is c) ('0' ∷ '1' ∷ '2' ∷ '3' ∷ '4' ∷ '5' ∷ '6' ∷ '7' ∷ '8' ∷ '9' ∷ '-' ∷ '+' ∷ '.' ∷ [])

  header : List (List Char) → Bool
  header = all (λ f → not (starts (filterᵇ (λ c → not (is c ' ')) f)))
    where starts : List Char → Bool
          starts []      = false
          starts (c ∷ _) = numeric c

  -- `n` is the line's number, `first` whether no line has been read yet
  read : ℕ → Bool → List (List Char) → ℕ ⊎ List (List ℚ)
  read n first []       = inj₂ []
  read n first (l ∷ ls) with filterᵇ (λ c → not (is c ' ' ∨ is c '\r' ∨ is c '\t' ∨ is c '\xFEFF')) l
  ... | []      = read (suc n) first ls
  ... | '#' ∷ _ = read (suc n) first ls
  ... | cs@(_ ∷ _) with cut (λ c → is c ',') [] cs
  ...   | fs with row fs
  ...     | just qs = Sum.map₂ (qs ∷_) (read (suc n) false ls)
  ...     | nothing = if first ∧ header fs then read (suc n) false ls else inj₁ n

-- the rows of numbers in a text, or the number of the first line that is not one
rows : String → ℕ ⊎ List (List ℚ)
rows s = read 1 true (cut (λ c → is c '\n') [] (toList s))

-- the first two columns as points, and the first three
xy : List (List ℚ) → List (ℚ × ℚ)
xy = mapMaybe λ { (x ∷ y ∷ _) → just (x , y) ; _ → nothing }

xye : List (List ℚ) → List (ℚ × ℚ × ℚ)
xye = mapMaybe λ { (x ∷ y ∷ e ∷ _) → just (x , y , e) ; _ → nothing }

private
  _ : rows "x,y\r\n1,2.5\n# note\n-3, 0.25\n\n" ≡ inj₂ ((ι 1 ∷ decimal (+ 25) 1 ∷ []) ∷ (ℚ.- ι 3 ∷ decimal (+ 25) 2 ∷ []) ∷ [])
  _ = refl

  -- an empty field, an exponent in the first line, a second header
  _ : rows "1,,3\n" ≡ inj₁ 1
  _ = refl
  _ : rows "1e-5,2\n" ≡ inj₁ 1
  _ = refl
  _ : rows "x,y\n1,2\na,b\n" ≡ inj₁ 3
  _ = refl
