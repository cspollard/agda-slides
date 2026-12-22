{-# OPTIONS --without-K --allow-exec #-}

-- Talk on the standalone HTML backend, written to `out/emit-plain/` while typechecked.  Run by `make test-emit`.

module PlainEmit where

open import Data.Unit.Base using (⊤)

open import Slides.Backend.Plain using (defaultConfig)
open import Slides.Emit
open import Slides.Examples.Talk using (talk)

_ : ⊤
_ = emitPlain "out/emit-plain" defaultConfig talk
