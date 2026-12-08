{-# OPTIONS --safe --without-K #-}

-- One import for writing a deck: the authoring vocabulary (`Slides.Deck.DSL`), the `Talk` type,
-- the diagram operators (`Slides.Diagram.Convenience`), and the few `Data.*` names every deck needs
-- (lists, `ℕ`, `String`, pairs).  It only re-exports: no definitions, so no semantics, and the library's core modules
-- keep their narrow imports.
--
--   open import Slides.Prelude
--
-- Not included: `Slides.Deck.Anim`, which re-exports the whole moving-scene vocabulary (`now`,
-- `lit`, `Leaf`, ...); import what you use.  Its names no longer clash with this prelude:
-- the leaf text is `txtL` (`txt` is the diagram one) and the scene's parallel is `∥ₛ` (`∥` is
-- `beside`).  Also not included: `Slides.Math` (qualify it: `import Slides.Math as M`) and
-- `Slides.Plot.*`.  `text` is the DSL's inline text; the diagram one is
-- `Slides.Diagram.Convenience.text`.  Geometry constructors such as `at`, `side`, `top` are in
-- scope, so a local helper may not be called `at`.

module Slides.Prelude where

open import Data.List.Base using (List; []; _∷_) public
open import Data.Nat.Base using (ℕ) public
open import Data.String.Base using (String) public
open import Data.Product.Base using (_×_; _,_) public

open import Slides.Deck.DSL public
open import Slides.Deck.Talk using (Talk) public
-- the operators, shapes, edges and nodes; the helper vocabulary (`card`, `cat`, `layers`, `lines`, `dim`,
-- `big`, `bold`, `tagged`, `boxWidth`, `topAligned`, `hcatA`, `vcatA`, `circle`) is left to an explicit
-- `open import Slides.Diagram.Convenience using (…)`, so that a deck can use those names for itself
open import Slides.Diagram.Convenience
  hiding (text; Text; card; cat; catE; layers; lines; dim; big; bold; tagged; boxWidth; topAligned; hcatA; vcatA; circle) public
