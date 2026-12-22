{-# OPTIONS --without-K --guardedness #-}

-- Must FAIL when run: the talk uses "plto.svg" and the theme "thmee.css", neither in the output
-- directory, and a code language adds an uncounted fragment.  Build and run by
-- `make test-missing-figure`.

module MissingFigureMain where

open import Data.List.Base using (_∷_; [])
open import IO using (Main; run)

open import Slides.Backend.Reveal using (RevealConfig; Theme; defaultConfig; blackTheme)
open import Slides.Driver
open import Slides.Deck.DSL

talk : Talk
talk = slide (do
  figure "plto.svg" "a typo"
  code "x fragment" "y")

main : Main
main = run (writeRevealDeck "out/missing-figure" config talk)
  where
    config = record defaultConfig { theme = record blackTheme { stylesheets = "thmee.css" ∷ [] } }
