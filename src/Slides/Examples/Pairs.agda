{-# OPTIONS --safe --without-K #-}

-- "It Just Takes Two: Scaling Amortized Inference to Large Sets" (Wehenkel, Kagan, Heinrich,
-- Pollard; arXiv:2605.07972): a 45-minute seminar for statisticians and physicists, 25 slides, a
-- discussion slide and ten backups.  The outline is `plans/PairsTalk.md`: one headline equation, plot
-- or concept per slide, the title states the message, and what is said is in the notes (press `s`).
-- Figures are in `PairsFigures`, their numbers in `PairsData`.  Build with `make pairs`.

module Slides.Examples.Pairs where

open import Data.List using (List; _∷_; [])
open import Data.Nat using (ℕ)
open import Data.String using (String)
import Data.Vec.Base as Vec

open import Slides.Deck.Talk using (Talk)
open import Slides.Deck.DSL hiding (text)
open import Slides.Diagram.Syntax using (Dia)
open import Slides.Examples.PairsData using (featuresCNN; featuresResNet)
open import Slides.Examples.PairsFigures
open import Slides.Examples.PairsHero using (heroLoop)
import Slides.Math as M
open M using (Math)
open import Slides.Math.Names using (θ; ψ)

------------------------------------------------------------------------
-- Mathematics

X N xᵢ T[X] : Math
X    = "X"
N    = "N"
xᵢ   = M.idx "x" "i"
T[X] = M.call "T" (X ∷ [])

infix 4 _∣_
_∣_ : Math → Math → Math
_∣_ = M.rel M.mid

p q : Math → Math
p a = M.call "p" (a ∷ [])
q a = M.call "q" (a ∷ [])

Σᵢ : Math → Math
Σᵢ = M.sum "i" (M.raw "")

-- x ~ Normal(mean, 1)
normal : Math → Math → Math
normal x mean = M.juxt x (M.juxt (M.raw "\\sim") (M.juxt (M.text "Normal") (M.paren (M.tuple (mean ∷ 1 ∷ [])))))

-- maximise E[ log a ]
maximise : Math → Math
maximise a = M.juxt (M.text "maximize ") (M.juxt (M.bb "E") (M.juxt (M.raw "\\big[\\log") (M.juxt a (M.raw "\\big]"))))

additive : Math
additive = M.rel M.eq (M.call "g" ("a" ∷ []) M.+ M.call "g" ("b" ∷ [])) (M.call "h" ("a" M.+ "b" ∷ []))

-- h(X) · ½ [1 + exp(θ Σxᵢ − Nθ²/2)]
switched : Math
switched = M.rel M.eq (p (X ∣ θ))
  (M.juxt (M.call "h" (X ∷ []))
    (M.juxt (M.frac 1 2)
      (M.paren (1 M.+ M.fn M.exp (M.juxt θ (Σᵢ xᵢ) M.- M.frac (M.juxt N (M.pow θ 2)) 2)))))

------------------------------------------------------------------------
-- Looks (`assets/pairs/pairs.css`)

-- the one equation of a slide; the one sentence; the source of a figure; dense backup text
headline : Math → Body
headline m = classed "headline" (displayMath m)

statement source compact : Body → Body
statement = classed "statement"
source    = classed "small source"
compact   = classed "compact"

-- the one figure of a slide
fig : String → ℕ → Dia ℕ → Body
fig = diagram

pairs : Talk
pairs = do

  ----------------------------------------------------------------------
  -- A. The question (4 min)

  slide do
    classed "hero-bg hero-title" (animateLoop "hero-title" 100 100 (heroLoop 26 7))
    classed "title-copy" (heading 1 "It Just Takes Two")
    classed "title-copy subtitle" "Scaling Amortized Inference to Large Sets"
    classed "title-copy authors" "Chris Pollard"
    classed "title-copy small" (md "Wehenkel, Kagan, Heinrich, Pollard · NeurIPS 2026 · [arXiv:2605.07972](https://arxiv.org/abs/2605.07972)")
    notes "0.5 min. Story in one line: good summaries have always been the key to inference. Networks can learn them for complex data, and learning them from pairs is enough to use them on very large datasets."

  page "We want one parameter from many complicated observations" do
    fig "d-corner" 84 emptyCorner
    notes "2 min. Example: a signal fraction from many collision events that share an unknown energy scale. The talk is about reaching that corner. Give away the ending: \"By the end, I hope to convince you that learning from pairs of events is enough to get there.\""

  page "Two old questions, each with a classical and a neural answer" do
    classed "map" do
      pipeTable do
        • "|  | Classical | Neural |"
        • "| **Sufficiency:** what to keep? | Fisher, Barron & Sheu | Learned summaries |"
        • "| **Likelihood-free inference:** how to infer? | ABC, templates | Neural SBI |"
    notes "1.5 min. The map for Part I. Without a likelihood, everything depends on the summary, so the two questions are really one."

  ----------------------------------------------------------------------
  -- B. Classical sufficiency (9.5 min)

  page "A sufficient summary loses nothing about θ" do
    headline (M.rel M.eq (p (θ ∣ X)) (p (θ ∣ T[X])))
    notes "2 min. Fisher's idea (1922), in Bayesian form. Coin flips: keep the number of heads and N, forget the order."

  page "The likelihood is a function, not a number" do
    fig "d-likelihoods" 82 likelihoodPlot
    notes "2 min. Knowing the likelihood, or a likelihood ratio, at one θ is not sufficient. Keeping the whole curve, up to a constant, is sufficient, but a curve is not a handful of numbers we can store. So when do a few numbers fix the whole curve? Wording for this audience: avoid \"the likelihood is not sufficient\" without the qualifier. Statisticians will reply that the likelihood function, up to a constant, is minimal sufficient."

  page "In exponential families, a few sums fix the whole curve" do
    headline (M.rel M.eq T[X] (Σᵢ (M.call "S" (xᵢ ∷ []))))
    notes "2 min. For a Gaussian, Σx and Σx² are enough for 10 points or 10 million. Pitman-Koopman-Darmois: for iid data, under regularity conditions, only exponential families have a summary of fixed size."

  page "With enough averaged features, we can approximate much more" do
    animateActs "d-bumpy" 86 100 bumpyPlot
    notes "2 min. Barron & Sheu (1991) prove convergence for smooth log-densities. Fixed-size sums can be nearly sufficient well beyond textbook families. How many features do we need? Slide 22 answers that for PAIRS."

  page "A histogram is an average of per-event features" do
    fig "d-histogram" 88 histogramDia
    notes "1.5 min; skip if running late. Physicists have always done this. It works for any N, but binning fails when x has many dimensions. Can we learn the features instead?"

  ----------------------------------------------------------------------
  -- C. Likelihood-free inference (6 min)

  page "No likelihood? Simulate, summarize, compare" do
    classed "lower" (fig "d-simulate" 92 simulateDia)
    notes "2 min. Simulators are easy to run, but their likelihood is an integral over everything hidden: hard process, shower, detector. Statisticians use ABC, physicists use template histograms. Both rely on a hand-picked summary, and what it loses is lost for good. Cranmer, Brehmer & Louppe (2020) prefer the name \"simulation-based inference\"."

  page "The neural answer: learn the posterior from simulations" do
    headline (maximise (q (θ ∣ X)))
    classed "under" (md "over simulated pairs %m" (M.paren (M.tuple (θ ∷ X ∷ []))))
    notes "2 min. Neural posterior estimation, one of the routes reviewed by Cranmer et al. Train once, then get posteriors for new data almost instantly. For the frequentists: the learned posterior can also serve as a test statistic, calibrated with toys. Coverage then rests on the simulator and the calibration, and an imperfect network costs power, not validity."

  page "The network can learn its own sufficient summary" do
    headline (maximise (q (θ ∣ T[X])))
    classed "under" (md "over both %m *and* %m" "q" "T")
    notes "2 min. The best T keeps the most information about θ, so the ideal optimum is sufficient. Fisher derived T, and we train it. This handles complex x. Related: BayesFlow, Chen et al. (2020)."

  ----------------------------------------------------------------------
  -- D. Why large N is hard (5.5 min)

  page "A shared nuisance means we cannot multiply over events" do
    headline (M.rel M.neq (p (X ∣ θ)) (M.prod "i" (M.raw "") (p (xᵢ ∣ θ))))
    notes "2 min. Every event also teaches us about ψ, which sharpens what the others say about θ. Heinrich et al. (2024) make the case for treating the dataset as a whole."

  page "So learn from the whole set: embed, average, infer" do
    animateLoop "d-pipeline" 92 90 (marching pipelineDia)
    notes "2 min. Deep Sets: each x goes through the same network t, the outputs are averaged, and the average and N give the posterior. This is slide 6 with a learned S(x). Heinrich et al. (2024) did this for event ensembles of up to about 200 events."

  page "Training on whole sets hits a wall" do
    fig "d-memory" 84 memoryDia
    source "schematic"
    notes "1.5 min. Every training step processes all N observations of every dataset. Large N and complex x is still the empty corner of slide 2."

  ----------------------------------------------------------------------
  -- E. The PAIRS idea (10 min)

  page "Train small, deploy large" do
    classed "lower" (animateBoth "d-stages" 100 90 8 stageActs)
    notes "2.5 min. Learning what to keep needs only pairs. Learning how sharp the posterior is needs large N, but only sees one cached vector per dataset. Nuisances are just sampled in the simulation, so adding one doesn't add a network. For the statisticians: this is not pairwise or composite likelihood. Pairs are used only to learn the summary, and inference uses the whole dataset at once."

  page "Why one is not enough" do
    fig "d-cube" 82 cubePlot
    notes "2 min; protect this slide. To infer a Gaussian mean from one event, x³ is as good as x. Averaged over two events, it no longer gives the right answer: these two pairs have the same average of x³ and different averages of x."

  page "Why two is enough" do
    headline additive
    classed "headline tight then" (displayMath (M.juxt (M.raw "\\Longrightarrow\\quad") (M.juxt "g" (M.text " is a straight line"))))
    notes "2.5 min; protect this slide. g maps the learned feature to the true one. Pairs force it to respect addition, and only straight lines do (Cauchy). Straight lines pass through averages, so what works for 2 works for any N."

  page "The guarantee: sufficient at two, sufficient at every N" do
    statement do
      md "If one averaged summary is *minimal* sufficient at every %m, ideal training on sets of 1 and 2 finds it, for every %m." N N
    notes "1.5 min. Minimal means nothing in it is wasted, even for a single event. That word matters (backup B10). Ideal means a flexible enough network, unlimited simulations and perfect optimization. How close do we get? On a Gaussian with a known answer, an embedder trained on at most two points follows the exact posterior up to N = 100,000 (backup B1)."

  page "When should an average be enough?" do
    classed "lower" (fig "d-scale" 92 scaleDia)
    notes "1.5 min. With a shared nuisance, an averaged sufficient summary still exists in the exact case. Pairs are guaranteed to find it only if it is also minimal at every N (backup B10). Most real problems sit in the middle (Barron & Sheu), so the number of features matters and we need experiments."

  ----------------------------------------------------------------------
  -- F. Does it work? (7 min)

  page "A bump hunt: PAIRS matches MCMC" do
    fig "d-bumphunt" 84 bumpHuntPlot
    source "N = 100 events · paper, Fig. 2"
    notes "2 min. Signal fraction with unknown shared peak position, N = 100. Multiplying over events gives posteriors that are too wide, as slide 12 warned."

  page "With images, precision keeps improving up to N = 1000" do
    fig "d-digits" 84 digitsPlot
    source "average digit from images sharing an unknown rotation · paper, Table 4"
    notes "1.5 min; skip if running late. Average digit value from images with a shared unknown rotation. PAIRS falls from 0.075 to 0.008; single-event training stops at 0.038. This is one of four benchmarks, and not a clean sweep: pretraining on 1-10 events does better on the circle task, and gains on molecules are small (backup B5)."

  page "How many features? About 16 are enough here" do
    fig "d-features" 84 featuresPlot
    source "digit task · paper, Fig. 6"
    notes "2 min. This is the Barron & Sheu question from slide 7, answered by experiment. Every size improves with N, but small embeddings stay worse, and beyond 16 features there is little to gain. The theory asks for at least as many features as the sufficient statistic has. The authors read the plateau as the complexity of the problem, not of the network."

  page "The wall is gone: more than an order of magnitude less compute" do
    fig "d-compute" 82 computeDia
    source "training for N = 1000, nominal schedules timed on one GPU · paper, Table 12"
    notes "1.5 min. Large speed-ups, more than an order of magnitude, with no loss of accuracy on these two tasks: relative error at N = 1000, PAIRS against end-to-end, is 0.013 against 0.016 for circles and 0.008 against 0.010 for digits. Memory falls as well."

  ----------------------------------------------------------------------
  -- G. Perspective (3 min)

  page "How good must a summary be when N is huge?" do
    fig "d-precision" 84 precisionDia
    source "schematic, both axes logarithmic"
    notes "1.5 min. Posterior width shrinks like 1/√N, while the error from an imperfect summary does not. Somewhere the two cross. This is the limit to watch, and a natural question for this audience. It leads into the discussion."

  page "Two events are enough to learn what to average" do
    fig "d-filled" 84 filledCorner
    notes "1.5 min. Sufficiency says what to keep, neural SBI learns it, and pairs make it scale. The method opens the corner, and the points show how far it has been tested. Filling in the rest is where this community can help."

  page "Discussion" do
    classed "discussion" do
      bullets do
        md "**Precision:** how do we detect that a summary is no longer good enough at large %m?" N
        md "**Coverage:** calibration averaged over the prior is not coverage at fixed %m. How should we test it?" θ
        md "**Informative %m:** event counts often depend on %m. What if the distribution of %m changes?" N θ N
        md "**Many nuisances:** how does each approach scale to 100 or more, when most have little impact?"
        md "**Mismodelling:** more data makes simulator errors more visible."
        md "**Beyond averages:** what about maximum or attention pooling?"
    notes "Leave this slide on screen. Informative N is also left open by Heinrich et al. (2024)."

  ----------------------------------------------------------------------
  -- Backup

  page "B1 · Trained on pairs, tested to 100,000" do
    fig "d-gaussian" 84 gaussianPlot
    source "bivariate Gaussian, shared covariance · paper, Fig. 1"
    notes "PAIRS against the exact Gaussian posterior."

  page "B2 · Proof sketch" do
    classed "lower" (animateBoth "d-chain" 100 90 8 chainActs)
    notes "N = 1 gives t* = g(t). N = 2 makes g affine. Affine maps pass through averages."

  page "B3 · An averaged summary does not require an exponential family" do
    md "One fair switch %m, shared by the dataset, and %m:" (M.rel M.elem ψ (M.raw "\\{0, 1\\}"))
      (normal xᵢ (M.juxt ψ θ))
    classed "headline tight" (displayMath switched)
    md "The mean of %m, with %m, is minimal sufficient at every %m." "x" N N
    md "An exponential family needs %m for likelihood ratios of pairs; here that would mean %m, false whenever %m."
      (M.rel M.eq (M.juxt (M.call "R" ("x" ∷ "x" ∷ [])) (M.call "R" ("y" ∷ "y" ∷ []))) (M.pow (M.call "R" ("x" ∷ "y" ∷ [])) 2))
      (M.rel M.eq (M.pow (M.paren (M.pow "e" "x" M.- M.pow "e" "y")) 2) 0) (M.rel M.neq "x" "y")
    notes "R compares θ = 1 with θ = 0. This rules out the paper's Eq. (15) for every dimension and every choice of S, η, A and h, already at N = 2. Theorem 1 is not affected: it assumes an averaged sufficient summary exists and does not use Corollary 2. What to say instead: if p(x | θ, ψ) is an exponential family in x with the same S for all (θ, ψ), then ΣS(x), with N, is sufficient at every N, whatever the prior on ψ."

  page "B4 · Embedding size across backbones" do
    fig "d-sizes-key" 66 sizesKey
    columns do
      "simple CNN"
      fig "d-cnn" 100 (backbonePlot featuresCNN)
      column
      "ResNet"
      fig "d-resnet" 100 (backbonePlot featuresResNet)
    source "digit task; solid: PAIRS, dashed: trained on single events · paper, Fig. 10"
    notes "Sizes 1, 4, 16, 64 and 256 with a simple CNN and a ResNet, PAIRS against single-event training."

  page "B5 · All four benchmarks" do
    fig "d-b-key" 80 benchmarkKey
    classed "four" do
      columns do
        "circles"
        fig "d-b-circles" 100 circlesPlot
        column
        "digits"
        fig "d-b-digits" 100 digitsAllPlot
        column
        "3D objects"
        fig "d-b-objects" 100 objectsPlot
        column
        "molecules"
        fig "d-b-molecules" 100 moleculesPlot
    classed "compact dense" do
      pipeTable do
        • "| Test loss (NLL) at the largest N | Circles, 1000 | Digits, 1000 | 3D objects, 80 | Molecules, 100 |"
        • "| PAIRS | 0.35 | **−1.01** | **−4.45** | 1.89 |"
        • "| Trained on N = 1 | 1.17 | 0.21 | −4.17 | 1.97 |"
        • "| Trained on N = 1–10 | **0.05** | −0.89 | −4.21 | 2.45 |"
        • "| Fixed-width Gaussian | 11.47 | 1.38 | −1.99 | **1.68** |"
        • "| End-to-end, N = 1000 | 0.94 | −0.89 | – | – |"
    source "means over 3 seeds, best in bold · paper, Tables 1–8"
    notes "Where PAIRS does not win: pretraining on 1-10 events is better on circles, and on molecules the fixed-width Gaussian baseline has the best NLL."

  page "B6 · Generating images: an unseen view of a 3D scene" do
    fig "d-views" 84 viewsPlot
    source "from up to 100 other views of the scene · paper, Fig. 7"
    notes "Pixel error falls from 0.011 with one view to 0.004 with 100."

  page "B7 · Calibration" do
    columns do
      "PAIRS on the four benchmarks"
      fig "d-calibration" 100 calibrationPlot
      column
      "bump hunt, true signal fraction 0.2"
      fig "d-unbiased" 100 unbiasedPlot
    source "0 is perfect, 0.5 a constant estimator · paper, Figs. 8 and 9"
    notes "Left: absolute calibration AUC against N. Right: mean and width of the posterior at N = 100, averaged over datasets at each peak position."

  page "B8 · Two ways to handle nuisances" do
    compact do
      pipeTable do
        • "|  | Per-event ratios, then profile (ATLAS 2025) | Whole dataset, then marginalize (PAIRS) |"
        • "| **Learned** | Density ratios for each event | Summary and posterior for the dataset |"
        • "| **A new nuisance adds** | Networks for each process and variation, plus one fit parameter | One more random draw in the simulator |"
        • "| **A nuisance with no impact** | Still a fit parameter, unless pruned | Leaves the target posterior unchanged |"
        • "| **For each new dataset** | Profile fit: about 10 minutes for a few thousand events, about 10 hours for a few million (one CPU core) | Embed, average, one pass through the head |"
        • "| **Strength** | Explicit likelihood, familiar pulls and impacts, established on real data | Fixed number of networks, no fit |"
    source "fit times: ATLAS 2025, arXiv:2412.01600, Sec. 5.4"
    notes "Per-event NSBI is proven in a full LHC analysis, and PAIRS offers a complementary route when events and nuisances are many. ATLAS showed that neural SBI works in a complete measurement, with over 100 nuisance parameters. That is the foundation this builds on. Both routes need the simulator to describe each variation. The comparison is ours, not the paper's: PAIRS has not been shown with 100 or more nuisances."

  page "B9 · Memory and timing" do
    compact do
      pipeTable do
        • "| GPU-hours | Pretrain | Cache | Finetune | PAIRS total | Peak memory | End-to-end | Peak memory |"
        • "| Circles | 8.4 | 0.3 | 0.2 | **8.8** | 1.3 GiB | **202** | 22.5 GiB (est.) |"
        • "| Digits | 35 | 1.8 | 9.6 | **47** | 1.3 GiB | **3,119** | 21.3 GiB |"
        • "| 3D objects | 41 | 1.2 | 2.6 | **45** | 9.4 GiB | – | – |"
        • "| Molecules | 17 | 3.7 | 2 min | **21** | 3.7 GiB | – | – |"
        • "| Novel views | 237 | – | 36 | **274** | 22.5 GiB | – | – |"
    source "nominal schedules, timed on one Apple M3 Pro GPU: ratios carry over to other GPUs, absolute times do not · paper, Tables 11 and 12"
    notes "End-to-end is reported only where the paper trained it. The end-to-end time for circles is scaled from the largest batch that fits, and its memory is estimated."

  page "B10 · Why \"minimal\" matters: signal and control events" do
    classed "headline tight" do
      displayMath (M.juxt (normal "y" (θ M.+ ψ)) (M.juxt (M.raw "\\qquad") (normal "z" ψ)))
    bullets do
      md "For %m alone, storing %m or %m, plus the event type, is perfect on sets of 1 and 2, and *fails at 3*."
        θ (M.raw "+y") (M.raw "-c\\,z")
      md "A lone control event says nothing about %m, so no averaged summary is minimal at every %m, and the theorem does not apply." θ N
      md "Remedy: pretrain on %m together." (M.paren (M.tuple (θ ∷ ψ ∷ [])))
    notes "Signal events y, control events z, shared offset ψ. Open: whether wide networks trained on θ alone fail in practice. Not yet tested."
