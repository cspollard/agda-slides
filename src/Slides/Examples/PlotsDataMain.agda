{-# OPTIONS --without-K --guardedness #-}

-- The deck of `PlotsData`, with the data read from `data/spectrum.csv` (`make plot-data`).

module Slides.Examples.PlotsDataMain where

open import Data.List using (_∷_; [])
open import Data.Nat.Show using (show)
open import Data.String using (_++_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import IO using (Main; run; readFiniteFile; putStrLn; _>>=_; _>>_)
open import System.Exit using (exitFailure)

import Slides.Backend.Reveal as Reveal
open import Slides.Driver
open import Slides.Plot.Csv using (rows)
open import Slides.Examples.PlotsData using (talk)

config : Reveal.RevealConfig
config = record Reveal.defaultConfig
  { title = "Plot data"
  ; theme = record Reveal.blackTheme { stylesheets = "slides.css" ∷ "plots.css" ∷ [] } }

main : Main
main = run (readFiniteFile "data/spectrum.csv" >>= λ text → case rows text of λ where
  (inj₁ n)     → putStrLn ("data/spectrum.csv: line " ++ show n ++ " is not a row of numbers") >> exitFailure
  (inj₂ table) → writeRevealDeck "out/plot-data" config (talk table))
