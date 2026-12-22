{-# OPTIONS --safe --without-K #-}

-- The other IO edge, opt-in: a deck's files written while a module is typechecked, with no GHC.
--
--   {-# OPTIONS --without-K --allow-exec #-}
--   _ : ⊤
--   _ = emitReveal "out/mytalk" defaultConfig mytalk
--
-- The checks of `Slides.Driver` run first (`Slides.Backend.Checks`); a failed one is a type error
-- and nothing is written.  `test` and `tee` must be listed in `~/.agda/executables`; paths are
-- relative to the directory Agda runs in.  Agda skips a module whose interface is current, so
-- delete that to emit again.  Only small decks typecheck under the 2 GB cap.

module Slides.Emit where

open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String; _++_; unlines)
open import Data.Unit.Base using (⊤; tt)
open import Reflection using (TC; Term; typeError; strErr; unify; con; pure; _>>=_; _>>_)
open import Reflection.External using (CmdSpec; cmdSpec; Result; result; exitSuccess; exitFailure; unsafeRunCmdTC)

open import Slides.Deck.Talk using (Talk)
import Slides.Backend.Reveal as Reveal
import Slides.Backend.Plain as Plain
open import Slides.Backend.Checks using (required; insaneErrors; nameErrors)

private
  report : List String → TC ⊤
  report []         = pure tt
  report ms@(_ ∷ _) = typeError (strErr (unlines ms) ∷ [])

  missing : List (String × String) → TC (List String)
  missing []             = pure []
  missing ((f , m) ∷ fs) =
    unsafeRunCmdTC (cmdSpec "test" ("-f" ∷ f ∷ []) "") >>= λ r →
    missing fs >>= λ rest →
    pure (absent (Result.exitCode r) rest)
    where
      absent : _ → List String → List String
      absent exitSuccess     rest = rest
      absent (exitFailure _) rest = m ∷ rest

  -- not `runCmdTC`, whose error would quote the whole page
  write : String → String → TC ⊤
  write path page = unsafeRunCmdTC (cmdSpec "tee" (path ∷ []) page) >>= λ where
    (result exitSuccess     _ _) → pure tt
    (result (exitFailure _) _ e) → typeError (strErr ("cannot write " ++ path ++ ": " ++ e) ∷ [])

  -- `files` are (name, contents); all checks pass before any is written
  writeAll : String → List (String × String) → TC ⊤
  writeAll dir []                = pure tt
  writeAll dir ((f , page) ∷ fs) = write (dir ++ "/" ++ f) page >> writeAll dir fs

  emit : String → Talk → (assets : List String) → List (String × String) → Term → TC ⊤
  emit dir t assets files hole =
    report (nameErrors t) >>
    missing (required dir t assets) >>= λ ms → report (ms ++ˡ insaneErrors t) >>
    writeAll dir files >> unify hole (con (quote tt) [])

macro
  emitReveal : String → Reveal.RevealConfig → Talk → Term → TC ⊤
  emitReveal dir cfg t = emit dir t (Reveal.assets cfg)
    (("index.html" , Reveal.renderReveal cfg t) ∷ ("init.js" , Reveal.initScript t cfg) ∷ [])

  emitPlain : String → Plain.PlainConfig → Talk → Term → TC ⊤
  emitPlain dir cfg t = emit dir t (Plain.assets cfg) (("index.html" , Plain.renderPlain cfg t) ∷ [])
