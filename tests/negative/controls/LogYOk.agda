{-# OPTIONS --safe --without-K #-}

-- Control for ../LogX.agda: MUST typecheck (a logarithmic y axis).

module LogYOk where

open import Data.List.Base using ([])
open import Slides.Plot.Render
open import Slides.Scalar.Model.Rat using (ι)

ok : Plot
ok = plot 640 400 (axisSpec (ι 0) (ι 1) "x") (logAxis (ι 1) (ι 100) "y") []
