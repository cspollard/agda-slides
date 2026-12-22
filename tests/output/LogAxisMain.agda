{-# OPTIONS --without-K --guardedness #-}

-- Prints a page with one plot whose log y axis spans no two whole decades (2 … 8): its labels must
-- lie in the range.  Checked at run time (`make test-log-axis`) because the same statement by
-- `refl` exhausts memory.

module LogAxisMain where

open import IO using (Main; run; putStrLn)
open import Data.List.Base using ([])

open import Slides.Plot.Render
open import Slides.Scalar.Model.Rat using (ι)
open import Slides.Deck.DSL
open import Slides.Backend.Plain using (renderPlain; defaultConfig)

main : Main
main = run (putStrLn (renderPlain defaultConfig
  (slide (diagram "p" 50 (render (plot 640 400 (axisSpec (ι 0) (ι 1) "x") (logAxis (ι 2) (ι 8) "y") []))))))
