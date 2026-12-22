{-# OPTIONS --without-K --guardedness #-}

-- Must FAIL when run: two diagrams share the name "same", two slides the label "twice", and a
-- diagram takes the id another diagram's arrowhead already has.  Built and run by `make test-duplicate-name`.

module DuplicateNameMain where

open import IO using (Main; run)

open import Slides.Backend.Reveal using (defaultConfig)
open import Slides.Driver
open import Slides.Deck.DSL
open import Slides.Diagram.Convenience using (rect)

talk : Talk
talk = do
  slide (do diagram "same" 50 (rect 10 10); diagram "same" 50 (rect 20 20))
  label "twice" ⊳ slide (diagram "d" 50 (rect 10 10))
  label "twice" ⊳ slide (diagram "d-arrow" 50 (rect 10 10))

main : Main
main = run (writeRevealDeck "out/duplicate-name" defaultConfig talk)
