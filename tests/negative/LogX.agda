{-# OPTIONS --safe --without-K #-}

-- Must NOT typecheck: a logarithmic x axis, which the marks and ticks do not support (it was drawn
-- linear).
-- EXPECT: logarithmic !=< linear
-- Control: controls/LogYOk.agda.

module LogX where

open import Data.List.Base using ([])
open import Slides.Plot.Render
open import Slides.Scalar.Model.Rat using (ι)

bad : Plot
bad = plot 640 400 (logAxis (ι 1) (ι 100) "x") (axisSpec (ι 0) (ι 1) "y") []
