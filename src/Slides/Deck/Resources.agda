{-# OPTIONS --safe --without-K #-}

-- What a talk uses, found by reading it, so that an author never lists it: the IO edge
-- (`Slides.Driver`) checks it before writing anything.
--
--   `figuresOf`      the `src` of every `figure` block, in document order, containers included;
--                    each must be a file next to the rendered deck
--   `namesOf`        every element id the talk makes, in document order: slide labels, diagram,
--                    animation and mount names (with the ids derived from them) and `ref-KEY`; each
--                    must be unique (`duplicates` lists the repeats).  A style's `ident` inside a
--                    diagram is not read
--   `figuresOf-++`, `namesOf-++`   `f (xs ++ ys) ≡ f xs ++ f ys`: monoid homomorphisms from talks under
--                    `++` to lists

module Slides.Deck.Resources where

open import Data.List.Base using (List; []; _∷_; _++_; concatMap; map)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
open import Data.Bool.Base using (if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.String.Base using (String) renaming (_++_ to _++ˢ_)
open import Data.Maybe.Base using (maybe′)
open import Data.Product.Base using (proj₁)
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

-- the ids a drawing is written with: its own and its arrowhead marker's (`Diagram.Print`), and
-- for an animation that of the element around it
private
  drawn animated : String → List String
  drawn n    = n ∷ (n ++ˢ "-arrow") ∷ []
  animated n = (n ++ˢ "-frames") ∷ drawn n

mutual
  namesB : Block → List String
  namesB (diagram n _ _)            = drawn n
  namesB (animation n _ _ _)        = animated n
  namesB (animationLoop n _ _ _)    = animated n
  namesB (animationBoth n _ _ _ _ _) = animated n
  namesB (still n _ _)              = drawn n
  namesB (mount i)                  = i ∷ []
  namesB (references rs)            = map (λ r → "ref-" ++ˢ proj₁ r) rs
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
namesSlide s = maybe′ (λ l → l ∷ []) [] (Slide.label s) ++ concatMap namesF (toList (Slide.chunkL s))

namesOf : Talk → List String
namesOf t = concatMap namesSlide (slides t)

namesOf-++ : ∀ xs ys → namesOf (xs ++ ys) ≡ namesOf xs ++ namesOf ys
namesOf-++ xs ys = trans (cong (concatMap namesSlide) (slides-++ xs ys)) (ListP.concatMap-++ namesSlide (slides xs) (slides ys))

-- the names that occur again later in the list (once for each repeat)
duplicates : List String → List String
duplicates []       = []
duplicates (x ∷ xs) = (if any (x ==_) xs then x ∷ [] else []) ++ duplicates xs
