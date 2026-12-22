{-# OPTIONS --without-K --guardedness --allow-exec #-}

-- Must NOT typecheck: the deck of `MissingFigureMain`, with a figure that is not there.  Run by `make test-emit`.

module MissingFigureEmit where

open import Data.Unit.Base using (⊤)

open import Slides.Backend.Reveal using (defaultConfig)
open import Slides.Emit
open import MissingFigureMain using (talk)

_ : ⊤
_ = emitReveal "out/emit-missing" defaultConfig talk
