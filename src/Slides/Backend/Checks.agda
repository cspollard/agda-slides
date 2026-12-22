{-# OPTIONS --safe --without-K #-}

-- What must hold before a deck is written, as messages: the pure part shared by the two routes to
-- files, `Slides.Driver` (compiled) and `Slides.Emit` (while typechecking), which do the IO.

module Slides.Backend.Checks where

open import Data.Bool.Base using (Bool; if_then_else_; not)
open import Data.Bool.ListAction using (any)
open import Data.Char using (_≟_)
open import Data.List.Base using (List; []; _∷_; map; filterᵇ) renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String using (String; _++_; toList)
open import Relation.Nullary.Decidable using (⌊_⌋)

open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.Resources using (figuresOf; namesOf; duplicates)
open import Slides.Backend.Render.Sane using (saneTalk)

private
  remote? : String → Bool
  remote? s = any (λ c → ⌊ c ≟ ':' ⌋) (toList s)

-- the files that must be in `dir`, each as its path and what to say if it is not there
required : String → Talk → (assets : List String) → List (String × String)
required dir t assets = files "missing figure: " (figuresOf t) ++ˡ files "missing asset: " assets
  where
    files : String → List String → List (String × String)
    files what fs = map (λ f → dir ++ "/" ++ f , what ++ dir ++ "/" ++ f) (filterᵇ (λ f → not (remote? f)) fs)

insaneErrors : Talk → List String
insaneErrors t = if saneTalk t then [] else "a class string of the deck adds or hides a fragment" ∷ []

nameErrors : Talk → List String
nameErrors t = map (λ d → "duplicate name: " ++ d) (duplicates (namesOf t))
