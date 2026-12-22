{-# OPTIONS --safe --without-K #-}

-- A plot of data read from a file: the pure half (the parsed rows in, a deck out).  The file is
-- read by `PlotsDataMain` (`make plot-data`, from `data/spectrum.csv`).

module Slides.Examples.PlotsData where

open import Data.List using (List; _∷_; []; map)
open import Data.Rational using (ℚ)
open import Data.Maybe using (just; nothing)
open import Data.Product.Base using (_,_)

open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL
open import Slides.Plot.Csv
open import Slides.Plot.Mark
open import Slides.Plot.Render
open import Slides.Scalar.Model.Rat using (ι)

-- the first three columns are m, events and the error
spectrum : List (List ℚ) → Plot
spectrum table = plot 640 400 (axisSpec (ι 0) (ι 10) "m [GeV]") (axisSpec (ι 0) (ι 100) "events")
  ( series (errors (colour 4) pts) nothing
  ∷ series (scatter (colour 4) (map (λ { (x , y , _) → x , y }) pts)) (just "data")
  ∷ [] )
  where pts = xye table

talk : List (List ℚ) → Talk
talk table = do
  page "Data from a file" (do
    diagram "from-file" 80 (render (spectrum table)))
