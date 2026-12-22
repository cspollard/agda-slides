{-# OPTIONS --safe --without-K #-}

-- A ragged row leaves the `rectangular` argument of `pipeTable` unsolved, at the call.
-- EXPECT: RaggedTable.agda:12,7-44
-- Control: controls/RectTableOk.agda.

module RaggedTable where

open import Slides.Prelude

bad : Body
bad = pipeTable ("a | b" ∷ "1 | 2 | 3" ∷ [])
