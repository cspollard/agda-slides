{-# OPTIONS --safe --without-K #-}

-- `pause` inside containers.  A pause in a column hides the rest of that column only; the steps of a
-- slide are its fragments in document order.  Here: the left column's pause is step 1, the right
-- column's step 2, the box's step 3, the slide's own step 4.  Checked by `refl`: four steps, and the
-- left column's nested flow is its first chunk then one fragment (`Slides.Deck.Syntax.flowOf`).

module Slides.Examples.Nested where

open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Slides.Prelude
open import Slides.Deck.Steps using (chunkSteps)
open import Slides.Deck.Syntax using (chunks; flowOf)
open import Slides.Deck.Steps using (flowSteps)
open import Slides.Deck.Anim using (revealAt)
open import Data.List.Base using (length)

leftCol rightCol : Body
leftCol = do
  paragraph "left, from the start"
  pause
  paragraph "left, after one step"
rightCol = do
  paragraph "right, from the start"
  pause
  paragraph "right, after another"

demo : Body
demo = do
  heading 2 "Pause inside a container"
  columns (do
    leftCol
    column
    rightCol)
  box "Box" (do paragraph "a box"; pause; paragraph "its own pause")
  pause
  paragraph "after everything"

-- one step per pause, wherever it is
steps : chunkSteps (chunks demo) ≡ 4
steps = refl

-- a nested body has the steps of the chunks it was made from
columnSteps : flowSteps (flowOf leftCol) ≡ 1
columnSteps = refl

demoSlide : Talk
demoSlide = slide demo

-- a diagram built up layer by layer: one act (reveal step) per layer
layered : Body
layered = diagramSteps "build" 60 120 60
  ( (0 , 0 , rect 100 40) ∷ (80 , 30 , rectangle 20 20 (fill "#c96")) ∷ [] )

acts : length (revealAt 120 60 ((0 , 0 , rect 1 1) ∷ (5 , 5 , rect 2 2) ∷ (9 , 9 , rect 3 3) ∷ [])) ≡ 3
acts = refl
