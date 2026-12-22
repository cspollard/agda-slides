{-# OPTIONS --safe --without-K #-}

-- The deck of the rebound-keys browser test (`KeysMain`, `make test-keys`).

module Slides.Examples.Keys where

open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL

keysDeck : Talk
keysDeck = do
  page "Keys" (do
    paragraph "first"
    pause
    paragraph "second")
  slide (heading 2 "Two")
