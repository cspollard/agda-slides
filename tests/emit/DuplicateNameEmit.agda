{-# OPTIONS --without-K --guardedness --allow-exec #-}

-- Must NOT typecheck: the deck of `DuplicateNameMain`, with a name used twice.  Run by `make test-emit`.

module DuplicateNameEmit where

open import Data.Unit.Base using (⊤)

open import Slides.Backend.Reveal using (defaultConfig)
open import Slides.Emit
open import DuplicateNameMain using (talk)

_ : ⊤
_ = emitReveal "out/emit-duplicate" defaultConfig talk
