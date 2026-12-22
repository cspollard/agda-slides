{-# OPTIONS --without-K --guardedness #-}

-- The IO edge: a `Talk` rendered to files.  A deck's `Main` is
--
--   main = run (writeRevealDeck "out/mytalk" defaultConfig mytalk)
--
-- The directory must already hold the assets; only generated files are written.  Before writing,
-- every figure the talk uses (`Slides.Deck.Resources`) and every stylesheet and script of the deck
-- the page links (the backend's `assets`; not the reveal.js or KaTeX distributions) must be a file in
-- it, or the run stops with the list of missing ones and a failing exit code.  A source with a `:` in
-- it (a URL) is not checked.  The run also stops if the deck is not `saneTalk`
-- (`Slides.Backend.Render.Sane`: the page would step through other fragments than the model counts),
-- so `render-fragments` and `ticks-fragments` hold of every deck written.
-- Likewise an element id made twice (`namesOf`: labels, names, bibliography keys) stops the run.
-- The checks and their messages are `Slides.Backend.Checks`, shared with `Slides.Emit`.

module Slides.Driver where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String using (String; _++_; unlines)
open import IO using (IO; writeFile; putStrLn; _>>_; _>>=_; pure)
open import Level using (0ℓ)
open import Data.Unit.Polymorphic.Base using (⊤)
open import System.Directory using (doesFileExist)
open import System.Exit using (exitFailure)
open import System.FilePath.Posix using (mkFilePath)

open import Slides.Deck.Talk using (Talk)
import Slides.Backend.Reveal as Reveal
import Slides.Backend.Plain as Plain
open import Slides.Backend.Checks using (required; insaneErrors; nameErrors)

private
  missing : List (String × String) → IO (List String)
  missing []             = pure []
  missing ((f , m) ∷ fs) =
    doesFileExist (mkFilePath f) >>= λ found →
    missing fs >>= λ rest →
    pure (if found then rest else m ∷ rest)

  report : List String → IO (⊤ {0ℓ})
  report []  = pure _
  report ms  = putStrLn (unlines ms) >> exitFailure

-- stop, saying which figures and assets are missing from `dir`, and if the deck is not sane
checkDeck : String → Talk → (assets : List String) → IO (⊤ {0ℓ})
checkDeck dir t assets = missing (required dir t assets) >>= λ ms → report (ms ++ˡ insaneErrors t)

-- stop, saying which names are used twice
checkNames : Talk → IO (⊤ {0ℓ})
checkNames t = report (nameErrors t)

writeRevealDeck : String → Reveal.RevealConfig → Talk → IO (⊤ {0ℓ})
writeRevealDeck dir cfg t =
  checkNames t >> checkDeck dir t (Reveal.assets cfg) >>
  writeFile (dir ++ "/index.html") (Reveal.renderReveal cfg t)
  >> writeFile (dir ++ "/init.js") (Reveal.initScript t cfg)

writePlainDeck : String → Plain.PlainConfig → Talk → IO (⊤ {0ℓ})
writePlainDeck dir cfg t =
  checkNames t >> checkDeck dir t (Plain.assets cfg) >>
  writeFile (dir ++ "/index.html") (Plain.renderPlain cfg t)
