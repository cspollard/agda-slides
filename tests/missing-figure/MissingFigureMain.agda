{-# OPTIONS --without-K --guardedness #-}

-- Must FAIL when run: the talk uses "plto.svg", which is not in the output directory.  Build and run
-- by `make test-missing-figure`.

module MissingFigureMain where

open import IO using (Main; run)

open import Slides.Backend.Reveal using (defaultConfig)
open import Slides.Driver
open import Slides.Deck.DSL

talk : Talk
talk = slide (figure "plto.svg" "a typo")

main : Main
main = run (writeRevealDeck "out/missing-figure" defaultConfig talk)
