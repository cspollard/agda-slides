{-# OPTIONS --without-K --guardedness #-}

-- The IO edge: a `Talk` rendered to files.  A deck's `Main` is
--
--   main = run (writeRevealDeck "out/mytalk" defaultConfig mytalk)
--
-- The directory must already hold the assets; only generated files are written.  Before writing,
-- every figure the talk uses (`Slides.Deck.Resources`) must be a file in it, or the run stops with
-- the list of missing ones and a failing exit code.  A source with a `:` in it (a URL) is not checked.
-- Likewise a name used twice (`namesOf`: a diagram, animation or mount) stops the run, since it is an
-- element id.

module Slides.Driver where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Char using (_≟_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.String using (String; _++_; toList; unlines)
open import IO using (IO; writeFile; putStrLn; _>>_; _>>=_; pure)
open import Function.Base using (case_of_)
open import Level using (0ℓ)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import System.Directory using (doesFileExist)
open import System.Exit using (exitFailure)
open import System.FilePath.Posix using (mkFilePath)

open import Slides.Deck.Talk using (Talk)
import Slides.Backend.Reveal as Reveal
import Slides.Backend.Plain as Plain
open import Slides.Deck.Resources using (figuresOf; namesOf; duplicates)

private
  remote? : String → Bool
  remote? s = any (λ c → ⌊ c ≟ ':' ⌋) (toList s)

  missing : String → List String → IO (List String)
  missing dir []       = pure []
  missing dir (f ∷ fs) =
    (if remote? f then pure true else doesFileExist (mkFilePath (dir ++ "/" ++ f))) >>= λ found →
    missing dir fs >>= λ rest →
    pure (if found then rest else f ∷ rest)

-- stop, saying which figures are missing from `dir`
checkFigures : String → Talk → IO (⊤ {0ℓ})
checkFigures dir t = missing dir (figuresOf t) >>= λ { [] → pure _
  ; ms → putStrLn (unlines (map (λ f → "missing figure: " ++ dir ++ "/" ++ f) ms)) >> exitFailure }

-- stop, saying which names are used twice
checkNames : Talk → IO (⊤ {0ℓ})
checkNames t = case duplicates (namesOf t) of λ where
  [] → pure _
  ds → putStrLn (unlines (map (λ d → "duplicate name: " ++ d) ds)) >> exitFailure

checkTalk : String → Talk → IO (⊤ {0ℓ})
checkTalk dir t = checkNames t >> checkFigures dir t

writeRevealDeck : String → Reveal.RevealConfig → Talk → IO (⊤ {0ℓ})
writeRevealDeck dir cfg t =
  checkTalk dir t >>
  writeFile (dir ++ "/index.html") (Reveal.renderReveal cfg t)
  >> writeFile (dir ++ "/init.js") (Reveal.initScript t cfg)

writePlainDeck : String → Plain.PlainConfig → Talk → IO (⊤ {0ℓ})
writePlainDeck dir cfg t = checkTalk dir t >> writeFile (dir ++ "/index.html") (Plain.renderPlain cfg t)
