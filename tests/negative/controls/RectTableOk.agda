{-# OPTIONS --safe --without-K #-}

module RectTableOk where

open import Slides.Prelude
-- the content's `Tint` does not clash with the plot's `Mark`
open import Slides.Plot.Mark

good : Body
good = pipeTable ("a | b" ∷ "|---|---|" ∷ "1 | " ∷ [])
