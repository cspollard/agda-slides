{-# OPTIONS --safe --without-K #-}

-- Named slides (`label`) for the label-navigation test; not a golden.  Build with
-- `make labels`.  Slides from 0: intro, details, an unnamed one, the stack `more` (two), end.

module Slides.Examples.Labels where

open import Data.List using (_∷_; [])

open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL

labels : Talk
labels = do
  label "intro" ⊳ slide (do heading 1 "Intro"; paragraph "the first slide")
  label "details" ⊳ slide (do heading 2 "Details"
                              paragraph "visible from the start"
                              pause
                              paragraph "after one step")
  slide (do heading 2 "Unnamed"; paragraph "reachable by number only")
  label "more" & background "#000" ⊳ stack (do heading 2 "More A"; paragraph "top of the stack")
    ( (do heading 2 "More B"; paragraph "below it") ∷ [] )
  label "end" ⊳ slide (do heading 2 "End"; paragraph "the last slide")
