{-# OPTIONS --safe --without-K #-}

-- A deck of ready-made components (title, section, table, figure, citations, fragments) with
-- `Resources`: a citation of an undeclared reference is a type error, and a figure that is not a file
-- next to the deck stops the driver.  `make talk` (reveal.js), `make plain`.

module Slides.Examples.Talk where

open import Data.List using (_∷_; [])
open import Data.Product using (_,_)

open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL

resources : Resources
resources = record
  { references =
      ("Knuth84" , "D. Knuth. The TeXbook. Addison-Wesley, 1984.")
    ∷ ("Moggi91" , "E. Moggi. Notions of computation and monads. 1991.")
    ∷ []
  }

open Checked resources

talk : Talk
talk = do
  titleSlide "Verified slides" "free monads over containers" "A. Speaker"
  sectionSlide "Motivation"
  slide (withNotes "Say why." (do heading 2 "Why Agda?"
                                  incremental ("types for structure" ∷ "proofs for export" ∷ [])))
  slide (do heading 2 "Monads"
            paragraph ("Effects as monads " ⊕ cite "Moggi91" ⊕ ", typeset with " ⊕ cite "Knuth84"))
  slide (do heading 2 "Results"
            table ("backend" ∷ "slides" ∷ [])
              (("reveal.js" ∷ "10" ∷ []) ∷ ("plain html" ∷ "0" ∷ []) ∷ []))
  slide (do heading 2 "A figure"
            figure "plot.svg" "A checked figure")
  slide (do heading 2 "Reveal step by step"
            fragment (paragraph "first, a fragment")
            fragmentWith "fade-up" (paragraph "then one that fades up"))
  slide (do heading 2 "Compare"
            columns (do
              paragraph "left"
              column
              paragraph "right"))
  slide (do heading 2 "References"
            bibliography)
