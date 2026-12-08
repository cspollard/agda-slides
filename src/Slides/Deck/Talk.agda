{-# OPTIONS --safe --without-K #-}

-- A talk: a list of parts (a slide, or a vertical stack of slides, each with its `Look`),
-- the free monoid on them; backends are monoid homomorphisms from it (`Slides.Backend.Render`).
-- `slides` forgets the grouping, so a stack is layout only:
--   `slides-++`    slides (xs ++ ys) ≡ slides xs ++ slides ys
--   `slides-stack` slidesP (vstack l ss) ≡ toList ss
-- A stack's label is its first slide's.

module Slides.Deck.Talk where

open import Data.List.Base using (List; []; _∷_; _++_; concatMap; map)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
import Data.List.Properties as ListP
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_)
open import Data.Maybe.Properties using (<∣>-identityʳ; <∣>-assoc)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong₂)

open import Slides.Deck.Syntax

-- the options of a slide's `<section>` (a CSS colour, a reveal.js transition) and its label
record Look : Set where
  constructor look
  field
    background transition label : Maybe String

plainLook : Look
plainLook = look nothing nothing nothing

-- Looks as a monoid: `l & m` is `l` with every option `m` sets overridden (the later one wins, as
-- for `Style`'s `_⋄_`), the unit `plainLook`.  `l ⊳ t` applies `l` to every part of a talk, and an
-- option a part sets itself wins over `l` (the inner one wins).  A label goes to the first slide of
-- a part, so a stack is labelled by its first slide.
--   `&-assoc`, `&-idˡ`, `&-idʳ`   the monoid laws
--   `⊳-id`, `⊳-&`                 the monoid acts on talks: `plainLook ⊳ t ≡ t`, `l ⊳ (m ⊳ t) ≡ (l & m) ⊳ t`
--   `⊳-++`                        `l ⊳ (s ++ t) ≡ (l ⊳ s) ++ (l ⊳ t)`: it applies part by part
infixr 7 _&_
infixr 5 _⊳_

_&_ : Look → Look → Look
look b t l & look b′ t′ l′ = look (b′ <∣> b) (t′ <∣> t) (l′ <∣> l)

data Part : Set where
  solo   : Look → Slide → Part
  vstack : Look → List⁺ Slide → Part

Talk : Set
Talk = List Part

slidesP : Part → List Slide
slidesP (solo _ s)   = s ∷ []
slidesP (vstack _ ss) = toList ss

slides : Talk → List Slide
slides = concatMap slidesP

slides-++ : ∀ xs ys → slides (xs ++ ys) ≡ slides xs ++ slides ys
slides-++ = ListP.concatMap-++ slidesP

slides-stack : ∀ l ss → slidesP (vstack l ss) ≡ toList ss
slides-stack l ss = refl

relabel : Look → Slide → Slide
relabel m (slide lab ch) = slide (lab <∣> Look.label m) ch

applyPart : Look → Part → Part
applyPart l (solo o s)          = solo (l & o) (relabel l s)
applyPart l (vstack o (s ∷ ss)) = vstack (l & o) (relabel l s ∷ ss)

_⊳_ : Look → Talk → Talk
l ⊳ t = map (applyPart l) t

private
  look≡ : ∀ {b b′ t t′ l l′} → b ≡ b′ → t ≡ t′ → l ≡ l′ → look b t l ≡ look b′ t′ l′
  look≡ refl refl refl = refl

&-idˡ : ∀ l → plainLook & l ≡ l
&-idˡ (look b t l) = look≡ (<∣>-identityʳ b) (<∣>-identityʳ t) (<∣>-identityʳ l)

&-idʳ : ∀ l → l & plainLook ≡ l
&-idʳ l = refl

&-assoc : ∀ l m n → (l & m) & n ≡ l & (m & n)
&-assoc (look a b c) (look a′ b′ c′) (look a″ b″ c″) =
  look≡ (sym (<∣>-assoc a″ a′ a)) (sym (<∣>-assoc b″ b′ b)) (sym (<∣>-assoc c″ c′ c))

private
  slide≡ : ∀ {l l′ c} → l ≡ l′ → slide l c ≡ slide l′ c
  slide≡ refl = refl

applyPart-id : ∀ p → applyPart plainLook p ≡ p
applyPart-id (solo o (slide lab ch))          = cong₂ solo (&-idˡ o) (slide≡ (<∣>-identityʳ lab))
applyPart-id (vstack o (slide lab ch ∷ ss))   = cong₂ (λ x y → vstack x (y ∷ ss)) (&-idˡ o) (slide≡ (<∣>-identityʳ lab))

applyPart-& : ∀ l m p → applyPart l (applyPart m p) ≡ applyPart (l & m) p
applyPart-& l m (solo o (slide lab ch)) =
  cong₂ solo (sym (&-assoc l m o)) (slide≡ (<∣>-assoc lab (Look.label m) (Look.label l)))
applyPart-& l m (vstack o (slide lab ch ∷ ss)) =
  cong₂ (λ x y → vstack x (y ∷ ss)) (sym (&-assoc l m o)) (slide≡ (<∣>-assoc lab (Look.label m) (Look.label l)))

⊳-id : ∀ t → plainLook ⊳ t ≡ t
⊳-id []       = refl
⊳-id (p ∷ t) = cong₂ _∷_ (applyPart-id p) (⊳-id t)

⊳-& : ∀ l m t → l ⊳ (m ⊳ t) ≡ (l & m) ⊳ t
⊳-& l m []       = refl
⊳-& l m (p ∷ t) = cong₂ _∷_ (applyPart-& l m p) (⊳-& l m t)

⊳-++ : ∀ l s t → l ⊳ (s ++ t) ≡ (l ⊳ s) ++ (l ⊳ t)
⊳-++ l s t = ListP.map-++ (applyPart l) s t

-- reveal.js moves on a grid when a talk has a vertical stack, linearly otherwise
data Mode : Set where
  linear stacked : Mode

modeP : Part → Mode
modeP (solo _ _)   = linear
modeP (vstack _ _) = stacked

mode : Talk → Mode
mode []       = linear
mode (p ∷ ps) with modeP p
... | stacked = stacked
... | linear  = mode ps
