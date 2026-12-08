# The deck

The slides of the talk, in the order they are given; the figures, animations and the resources
they cite are in `Slides.Examples.Collider`.

```agda
{-# OPTIONS --safe --without-K #-}

module Slides.Examples.ColliderSlides where

open import Data.List using (_∷_; [])
open import Function using (_$_)

import Slides.Math as M
open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL
open import Slides.Examples.Collider using
  ( higgsDia; topDia; fiveSigma; grow; histogram; nllFormula; resources; scan
  ; scanSteps; significance; simDia; gridDia; pairsDia; socksDia; webDia; stages; tilesDia; lhcAnim; triggerAnim )
open import Slides.Examples.TitleAnim using (titleAnim)
open import Slides.Examples.ATLAS using (atlasTurned; atlasBare)

open Checked resources

collider : Talk
collider = do
```

**1. Title.**  `Inline` has no line break, so the title is two headings stacked (`h1 + h1` in the css).


```agda
  slide $ do
    heading 1 "how collider physics is"
    heading 1 "accelerating data science"
    classed "subtitle" (paragraph "the biggest machine ever built as a data-science lab")
    classed "authors" (paragraph "Chris Pollard · Warwick")
    animateLoop "d-title" 85 200 titleAnim

  slide $ do
    heading 2 "curiosity-driven particle physics"
    columns
      ( fragment (diagram "d-higgs" 50 higgsDia)
      ∷ fragment (diagram "d-top" 50 topDia)
      ∷ [] )
    fragment (classed "center" (paragraph "huge (cosmological-scale) implications"))
    fragment (classed "center" (paragraph "only the LHC can produce these particles"))

  slide $
    classed "cover" $ do
      placed 0 0 100 100 $
        figureUnchecked "LHC-FCC.jpg" ""
      classed "cover-text" $ placed 0 0 100 100 $
        fragment $ paragraph "the largest machine(s) ever constructed"

  slide $ do
    heading 2 "the ATLAS detector"
    diagram "d-atlas" 60 atlasTurned
    columns
      ( fragment (classed "callout" $ paragraph "~100 million readout channels")
      ∷ fragment (classed "callout" $ paragraph "1.5-2 MB per bunch crossing")
      ∷ []
      )

  slide $
    classed "cover" $ placed 0 0 100 100 $
      figureUnchecked "CMSID.jpg" ""

  slide $
    classed "cover" $ placed 0 0 100 100 $
      figureUnchecked "ATLASMS.jpg" ""

  slide $ do
    heading 2 "collaboration → the world wide web"
    diagram "d-web" 100 webDia
    fragment (classed "callout" (paragraph "thousands of physicists, one detector and dataset"))
    fragment (classed "callout" (paragraph ("needed a way to share: the web " ∷ cite "TBL89" ∷ [])))
    fragment (classed "callout" (paragraph "it outgrew its purpose!"))

  slide $ do
    heading 2 "a data firehose"
    animateLoop "d-lhc" 50 60 lhcAnim
    pause
    columns
      ( classed "callout" (paragraph "LHC bunches cross 40 million times per second")
      ∷ classed "callout" (paragraph "about 65 $pp$ collisions per bunch crossing (→ 200 after upgrade)")
      ∷ []
      )
    pause
    columns
      ( classed "callout" (paragraph "~1 billion collisions per second (!)")
      ∷ classed "callout" (paragraph "→ 100TB/s of data per experiment (!)")
      ∷ []
      )

  slide $ do
    heading 2 "a data firehose"
    columns
      ( classed "callout" (paragraph "ATLAS can store about 5000 bunch crossings per second")
      ∷ classed "callout" (paragraph "computers are not fast enough → custom hardware solutions")
      ∷ []
      )
    pause
    columns
      ( classed "callout" (paragraph ("now running sophisticated ML algorithms on FPGAs: very fast ("
          ∷ link "https://fastmachinelearning.org/hls4ml/" ("hls4ml" ∷ [])
          ∷ ", "
          ∷ link "https://fastmachinelearning.org" ("FastML" ∷ [])
          ∷ ")" ∷ []))
      ∷ classed "callout" (paragraph "industry adoption is following")
      ∷ []
      )
    pause
    animateLoop "d-trigger" 100 60 triggerAnim

  slide $ do
    heading 2 "the computing grid"
    diagram "d-grid" 75 gridDia
    fragment (classed "callout" (paragraph "the data are too big to move! send the code to the data..."))
    fragment (classed "callout" (paragraph "170+ computing sites in 40+ countries"))
    fragment (classed "callout" (paragraph "with this much data, one must think carefully about how to summarize events"))

  slide $ do
    heading 2 "statistics with socks"
    diagram "d-socks" 40 socksDia
    incremental
      $ "what fraction of the 🧦 in your drawer are black $f_\\blacksquare$?"
      ∷ "you pull out one sock: black"
      ∷ "you pull out another: blue"
      ∷ "what is your best guess of $f_\\blacksquare$?"
      ∷ "what did you \"store\" in your head to get a number?"
      ∷ "what would you \"store\" in your head if you had a $\\textcolor{#d62839}{\\text{billion}}$ socks?"
      ∷ []

  slide $ do
    heading 2 "estimating a parameter: slide the template"
    animate "d-scan" 90 120 (scan scanSteps 0 ∷ [])
    fragment $ classed "callout" (paragraph "the best choice of $\\mu$ is the one that describes the data best")
    fragment $ classed "callout" (paragraph "how well each $\\mu$ describes the data compared to best determines the uncertainty on $\\mu$")

  slide $ do
    heading 2 "more data, a tighter likelihood"
    animate "d-grow" 75 150 (grow 0 stages ∷ [])
    pause
    classed "callout"
      (paragraph "each additional event makes the minimum sharper.")
    pause
    classed "callout"
      (paragraph "the width of the curve is the uncertainty: more observations → more certainty")

  slide $ do
    heading 2 "waaaay beyond socks"
    columns
      ( diagram "d-atlas-bare" 100 atlasBare
      ∷ (do fragment (classed "callout" (paragraph "here we are far from counting 🧦"))
            fragment (classed "callout" (paragraph "our detector \"images\" are ~100 million numbers"))
            fragment (classed "callout" (paragraph "how do we find a good event summary that works for billions of events?"))
            fragment (classed "callout" (paragraph "want summaries to simply \"add up\"")))
      ∷ []
      )

  slide $ do
    heading 2 "billions of enormous events"
    diagram "d-pairs" 60 pairsDia
    pause
    paragraph ("this is a widespread problem: inference over many observations of complex data...")
    columns
      ( (fragment $ classed "callout" (paragraph "large-scale medical research"))
      ∷ (fragment $ classed "callout" (paragraph "electoral polling data"))
      ∷ (fragment $ classed "callout" (paragraph "accumulating smart-watch information"))
      ∷ []
      )
    pause
    paragraph ("together with Apple, we derived neural summaries of complex image data that accumulates cleanly up to billions of datapoints " ∷ cite "WKHP26" ∷ [])

  slide $ do
    classed "closing" (paragraph "bigger questions → better tools")
    classed "closing" $ incremental
      $ "collider physics poses unique challenges: fast, hard-hitting data"
      ∷ "overcoming these with clever data engineering enables top-notch science..."
      ∷ "...and it's loads of fun"
      ∷ "many of these problems are not unique to collider physics"
      ∷ "percolation to non-scientific activities ongoing"
      ∷ "happy to take questions!"
      ∷ []
    -- TODO
    -- include nice animation from the title slide.

  slide $ do
    heading 2 "references"
    bibliography
```