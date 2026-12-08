{-# OPTIONS --safe --without-K #-}

-- Decks: a scene of scenes over content leaves.
--
--   Body        what an author writes for a slide: blocks and `pause`s (the free monoid)
--   chunks b    the blocks between pauses
--   slideScene  `chunk 0 ∥ delay (gap 0 1) (chunk 1 ∥ delay (gap 1 2) (...))`, held for `ticks` ticks:
--               a tick is a page step, a fragment (`Slides.Deck.Steps`), not a chunk
--   Deck        a scene whose leaves are slides in sequence: a scene of scenes
--   flat        the deck as one scene over `Flow`: substitution of each slide's scene, `_>>=_`
--
--   `length-chunks`  a body has `1 + pauses` chunks, one tick each
--   `chunks-++`      chunks (xs ++ ys) ≡ glue (chunks xs) (chunks ys): the last chunk of xs
--                    joins the first of ys, so a pause in one body affects the next

module Slides.Deck.Syntax where

open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
import Data.List.NonEmpty as L⁺
open import Data.Maybe.Base using (Maybe; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; s≤s)
open import Data.String.Base using (String)
open import Data.Container.FreeMonad using (pure; _>>=_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; isEquivalence)
import Data.List.Properties as ListP
open import Level using (0ℓ)
open import Data.Product.Base using (_,′_)
open import Algebra.Bundles using (Monoid)
open import Algebra.Morphism.Structures using (module MagmaMorphisms; module MonoidMorphisms)

open import Slides.Scene.Syntax
open import Slides.Deck.Content
open import Slides.Deck.Steps using (chunkSteps; gap; flowSteps; flowSteps-++; laterSteps; wraps; wraps-≤1)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (subst)

-- `pause` cuts a body into chunks (fragments); `column` cuts the body of `columns` into columns (it is
-- inert anywhere else: a stray one changes nothing, and no content is lost)
data Item : Set where
  block  : Block → Item
  pause  : Item
  column : Item

Body : Set
Body = List Item

addBlock : Block → List⁺ Flow → List⁺ Flow
addBlock b (c ∷ cs) = (b ∷ c) ∷ cs

chunks : Body → List⁺ Flow
chunks []              = [] ∷ []
chunks (block b ∷ xs)  = addBlock b (chunks xs)
chunks (pause ∷ xs)    = [] ∷ toList (chunks xs)
chunks (column ∷ xs)   = chunks xs

pauses : Body → ℕ
pauses []              = 0
pauses (block _ ∷ xs)  = pauses xs
pauses (pause ∷ xs)    = suc (pauses xs)
pauses (column ∷ xs)   = pauses xs

length-chunks : ∀ b → L⁺.length (chunks b) ≡ suc (pauses b)
length-chunks []             = refl
length-chunks (block _ ∷ xs) with chunks xs | length-chunks xs
... | c ∷ cs | e = e
length-chunks (pause ∷ xs)   = cong suc (length-chunks xs)
length-chunks (column ∷ xs)  = length-chunks xs

-- the chunks of a concatenation: the last chunk of the first body joins the first of the second
glueL : Flow → List Flow → List⁺ Flow → List⁺ Flow
glueL c []       (d ∷ ds) = (c ++ d) ∷ ds
glueL c (e ∷ es) ys       = c ∷ toList (glueL e es ys)

glue : List⁺ Flow → List⁺ Flow → List⁺ Flow
glue (c ∷ cs) = glueL c cs

glue-nil : ∀ ys → glue ([] ∷ []) ys ≡ ys
glue-nil (d ∷ ds) = refl

private
  addBlock-glue : ∀ b xs ys → addBlock b (glue xs ys) ≡ glue (addBlock b xs) ys
  addBlock-glue b (c ∷ [])     (d ∷ ds) = refl
  addBlock-glue b (c ∷ e ∷ es) ys       = refl

chunks-++ : ∀ xs ys → chunks (xs ++ ys) ≡ glue (chunks xs) (chunks ys)
chunks-++ []             ys = sym (glue-nil (chunks ys))
chunks-++ (block b ∷ xs) ys = trans (cong (addBlock b) (chunks-++ xs ys)) (addBlock-glue b (chunks xs) (chunks ys))
chunks-++ (pause ∷ xs)   ys with chunks xs | chunks (xs ++ ys) | chunks-++ xs ys
... | c ∷ cs | _ | refl = refl
chunks-++ (column ∷ xs)  ys = chunks-++ xs ys

-- `glue` is a monoid on `List⁺ Flow`, unit a single empty chunk
private
  consHead : Flow → List⁺ Flow → List⁺ Flow
  consHead c (d ∷ ds) = (c ++ d) ∷ ds

  glueL-++ : ∀ c d ds ys → glueL (c ++ d) ds ys ≡ consHead c (glueL d ds ys)
  glueL-++ c d []       (e ∷ es) = cong (_∷ es) (ListP.++-assoc c d e)
  glueL-++ c d (_ ∷ ds) ys       = refl

  glueL-assoc : ∀ c cs ys zs → glue (glueL c cs ys) zs ≡ glueL c cs (glue ys zs)
  glueL-assoc c []       (d ∷ ds) zs = glueL-++ c d ds zs
  glueL-assoc c (e ∷ es) ys       zs = cong (λ r → c ∷ toList r) (glueL-assoc e es ys zs)

  glueL-unitʳ : ∀ c cs → glueL c cs ([] ∷ []) ≡ c ∷ cs
  glueL-unitʳ c []       = cong (_∷ []) (ListP.++-identityʳ c)
  glueL-unitʳ c (e ∷ es) = cong (λ r → c ∷ toList r) (glueL-unitʳ e es)

glue-assoc : ∀ xs ys zs → glue (glue xs ys) zs ≡ glue xs (glue ys zs)
glue-assoc (c ∷ cs) = glueL-assoc c cs

glue-unitʳ : ∀ xs → glue xs ([] ∷ []) ≡ xs
glue-unitʳ (c ∷ cs) = glueL-unitʳ c cs

glueMonoid : Monoid 0ℓ 0ℓ
glueMonoid = record
  { Carrier  = List⁺ Flow
  ; _≈_      = _≡_
  ; _∙_      = glue
  ; ε        = [] ∷ []
  ; isMonoid = record
      { isSemigroup = record
          { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ glue }
          ; assoc   = glue-assoc }
      ; identity = glue-nil ,′ glue-unitʳ }
  }

-- ... and `chunks` is a monoid homomorphism from bodies under concatenation
module _ where
  open MonoidMorphisms (Monoid.rawMonoid (ListP.++-monoid Item)) (Monoid.rawMonoid glueMonoid)
  open MagmaMorphisms (Monoid.rawMagma (ListP.++-monoid Item)) (Monoid.rawMagma glueMonoid)

  chunks-isMonoidHomomorphism : IsMonoidHomomorphism chunks
  chunks-isMonoidHomomorphism = record
    { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = cong chunks }
        ; homo = chunks-++ }
    ; ε-homo = refl }

-- the columns of the body of `columns`: the bodies between `column`s (one more than there are of them)
columnsOf : Body → List⁺ Body
columnsOf []              = [] ∷ []
columnsOf (column ∷ xs)   = [] ∷ toList (columnsOf xs)
columnsOf (block b ∷ xs)  = addItem (block b) (columnsOf xs)
  where addItem : Item → List⁺ Body → List⁺ Body
        addItem i (c ∷ cs) = (i ∷ c) ∷ cs
columnsOf (pause ∷ xs)    = addItem′ (columnsOf xs)
  where addItem′ : List⁺ Body → List⁺ Body
        addItem′ (c ∷ cs) = (pause ∷ c) ∷ cs

-- how many `column`s a body has
columnMarks : Body → ℕ
columnMarks []              = 0
columnMarks (column ∷ xs)   = suc (columnMarks xs)
columnMarks (block _ ∷ xs)  = columnMarks xs
columnMarks (pause ∷ xs)    = columnMarks xs

length-columnsOf : ∀ b → L⁺.length (columnsOf b) ≡ suc (columnMarks b)
length-columnsOf []              = refl
length-columnsOf (column ∷ xs)   = cong suc (length-columnsOf xs)
length-columnsOf (block b ∷ xs)  with columnsOf xs | length-columnsOf xs
... | c ∷ cs | e = e
length-columnsOf (pause ∷ xs)    with columnsOf xs | length-columnsOf xs
... | c ∷ cs | e = e

-- A body nested in a container (a column, a box, a fragment): its pauses are local to the container.
-- Each later chunk that shows something becomes a `fragment` holding it and the chunks after it,
-- the steps of the container being the page's fragments in document order; a chunk of only notes
-- or scripts (`wraps` 0) shows nothing, so it joins the chunk before it, as at the top of a slide.
--   `nestSteps`  the steps of the nested flow are those of the chunks: `chunkSteps (c ∷ cs)`
nestChunks : Flow → List Flow → Flow
nestChunks c []       = c
nestChunks c (d ∷ ds) with wraps d
... | zero  = nestChunks (c ++ d) ds
... | suc _ = c ++ fragment nothing (nestChunks d ds) ∷ []

flowOf : Body → Flow
flowOf b with chunks b
... | c ∷ cs = nestChunks c cs

private
  wraps≡1 : ∀ d k → wraps d ≡ suc k → k ≡ 0
  wraps≡1 d k e = ℕP.n≤0⇒n≡0 (ℕP.≤-pred (subst (_≤ 1) e (wraps-≤1 d)))

nestSteps : ∀ c ds → flowSteps (nestChunks c ds) ≡ flowSteps c + laterSteps ds
nestSteps c []       = sym (ℕP.+-identityʳ _)
nestSteps c (d ∷ ds) with wraps d in e
... | zero  = trans (nestSteps (c ++ d) ds)
                    (trans (cong (_+ laterSteps ds) (flowSteps-++ c d)) (ℕP.+-assoc (flowSteps c) (flowSteps d) (laterSteps ds)))
... | suc k = subst (λ j → flowSteps (c ++ fragment nothing (nestChunks d ds) ∷ []) ≡ flowSteps c + (suc j + flowSteps d + laterSteps ds))
                    (sym (wraps≡1 d k e)) base
  where
    base : flowSteps (c ++ fragment nothing (nestChunks d ds) ∷ []) ≡ flowSteps c + (suc 0 + flowSteps d + laterSteps ds)
    base = trans (flowSteps-++ c (fragment nothing (nestChunks d ds) ∷ []))
                 (cong (flowSteps c +_) (trans (ℕP.+-identityʳ _) (cong suc (nestSteps d ds))))

flowOf-steps : ∀ b → flowSteps (flowOf b) ≡ chunkSteps (chunks b)
flowOf-steps b with chunks b
... | c ∷ cs = nestSteps c cs

-- Scenes

record Slide : Set where
  constructor slide
  field
    label  : Maybe String
    chunkL : List⁺ Flow

mkSlide : Maybe String → Body → Slide
mkSlide l b = slide l (chunks b)

-- the number of ticks (states) of a slide: the first chunk, then one per fragment the page reveals
ticks : Slide → ℕ
ticks s = suc (chunkSteps (Slide.chunkL s))

-- chunk `d` from the step at which its fragment appears, `gap c d` after `c`'s
chunkFrom : Flow → List Flow → Scene ℕ ⊥ Flow
chunkFrom c []       = pure c
chunkFrom c (d ∷ ds) = pure c ∥ delay (gap c d) (chunkFrom d ds)

chunkScene : List⁺ Flow → Scene ℕ ⊥ Flow
chunkScene (c ∷ cs) = chunkFrom c cs

slideScene : Slide → Scene ℕ ⊥ Flow
slideScene s = hold (ticks s) (chunkScene (Slide.chunkL s))

Deck : Set
Deck = Scene ℕ ⊥ Slide

-- slides in sequence
deckFrom : Slide → List Slide → Deck
deckFrom s []       = pure s
deckFrom s (t ∷ ts) = pure s ⨾ deckFrom t ts

flat : Deck → Scene ℕ ⊥ Flow
flat d = d >>= slideScene
