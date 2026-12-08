{-# OPTIONS --safe --without-K #-}

-- What a talk uses, found by reading it, so that an author never lists it: the IO edge
-- (`Slides.Driver`) checks it before writing anything.
--
--   `figuresOf`      the `src` of every `figure` block, in document order, containers included;
--                    each must be a file next to the rendered deck
--   `namesOf`        the name of every diagram, animation and mount, in document order; the name is the
--                    element id, so each must be unique (`duplicates` lists the repeats)
--   `figuresOf-++`, `namesOf-++`   `f (xs ++ ys) ≡ f xs ++ f ys`: monoid homomorphisms from talks under
--                    `++` to lists

module Slides.Deck.Resources where

open import Data.List.Base using (List; []; _∷_; _++_; concatMap; map)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
open import Data.Bool.Base using (if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.String.Base using (String)
open import Data.String using (_==_)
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

-- Names

mutual
  namesB : Block → List String
  namesB (diagram n _ _)            = n ∷ []
  namesB (animation n _ _ _)        = n ∷ []
  namesB (animationLoop n _ _ _)    = n ∷ []
  namesB (animationBoth n _ _ _ _ _) = n ∷ []
  namesB (still n _ _)              = n ∷ []
  namesB (mount i)                  = i ∷ []
  namesB (columns cs)               = namesCols cs
  namesB (box _ f)                  = namesF f
  namesB (fragment _ f)             = namesF f
  namesB (classed _ f)              = namesF f
  namesB (placed _ _ _ _ f)         = namesF f
  namesB _                          = []

  namesF : Flow → List String
  namesF []       = []
  namesF (b ∷ bs) = namesB b ++ namesF bs

  namesCols : List Flow → List String
  namesCols []       = []
  namesCols (f ∷ fs) = namesF f ++ namesCols fs

namesSlide : Slide → List String
namesSlide s = concatMap namesF (toList (Slide.chunkL s))

namesOf : Talk → List String
namesOf t = concatMap namesSlide (slides t)

namesOf-++ : ∀ xs ys → namesOf (xs ++ ys) ≡ namesOf xs ++ namesOf ys
namesOf-++ xs ys = trans (cong (concatMap namesSlide) (slides-++ xs ys)) (ListP.concatMap-++ namesSlide (slides xs) (slides ys))

-- the names that occur again later in the list (once for each repeat)
duplicates : List String → List String
duplicates []       = []
duplicates (x ∷ xs) = (if any (x ==_) xs then x ∷ [] else []) ++ duplicates xs
