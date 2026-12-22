{-# OPTIONS --without-K --allow-exec #-}

-- Intro on reveal.js, written to `out/emit-intro/` while typechecked (`make emit-intro`).

module IntroEmit where

open import Data.Unit.Base using (⊤)

open import Slides.Backend.Reveal using (defaultConfig)
open import Slides.Emit
open import Slides.Examples.Intro using (demo)

_ : ⊤
_ = emitReveal "out/emit-intro" defaultConfig demo
