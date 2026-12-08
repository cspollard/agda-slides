{-# OPTIONS --safe --without-K #-}

-- The escape hatch: JavaScript run once when a slide is shown, and an empty element for it to fill.
-- Not in `Slides.Prelude` or `Slides.Deck.DSL`: a deck that needs it says so with
-- `open import Slides.Deck.Raw`.  Nothing in the model sees the script (it is an aside, so it
-- adds no step: `Slides.Deck.Steps.aside?`).

module Slides.Deck.Raw where

open import Data.List.Base using (_∷_; [])
open import Data.String.Base using (String)

import Slides.Deck.Content as C
open import Slides.Deck.Syntax using (Body; block)

script mount : String → Body
script js = block (C.script js) ∷ []
mount i = block (C.mount i) ∷ []
