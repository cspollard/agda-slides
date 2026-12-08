{-# OPTIONS --safe --without-K #-}

-- The image files a talk uses, found by reading it, so that an author never lists them: the IO
-- edge (`Slides.Driver`) checks that each is a file next to the rendered deck.
--
--   `figuresOf`      the `src` of every `figure` block, in document order, containers included
--   `figuresOf-++`   `figuresOf (xs ++ ys) ≡ figuresOf xs ++ figuresOf ys`: a monoid homomorphism
--                    from talks under `++` to lists

module Slides.Deck.Resources where

open import Data.List.Base using (List; []; _∷_; _++_; concatMap; map)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
open import Data.String.Base using (String)
import Data.List.Properties as ListP

open import Slides.Deck.Content
open import Slides.Deck.Talk using (Talk; slides; slides-++)
open import Slides.Deck.Syntax using (Slide)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

mutual
  figuresB : Block → List String
  figuresB (figure src _ _)     = src ∷ []
  figuresB (columns cs)         = figuresCols cs
  figuresB (box _ f)            = figuresF f
  figuresB (fragment _ f)       = figuresF f
  figuresB (classed _ f)        = figuresF f
  figuresB (placed _ _ _ _ f)   = figuresF f
  figuresB _                    = []

  figuresF : Flow → List String
  figuresF []       = []
  figuresF (b ∷ bs) = figuresB b ++ figuresF bs

  figuresCols : List Flow → List String
  figuresCols []       = []
  figuresCols (f ∷ fs) = figuresF f ++ figuresCols fs

figuresSlide : Slide → List String
figuresSlide s = concatMap figuresF (toList (Slide.chunkL s))

figuresOf : Talk → List String
figuresOf t = concatMap figuresSlide (slides t)

figuresOf-++ : ∀ xs ys → figuresOf (xs ++ ys) ≡ figuresOf xs ++ figuresOf ys
figuresOf-++ xs ys = trans (cong (concatMap figuresSlide) (slides-++ xs ys)) (ListP.concatMap-++ figuresSlide (slides xs) (slides ys))
