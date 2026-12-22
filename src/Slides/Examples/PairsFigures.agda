{-# OPTIONS --safe --without-K #-}

-- The figures of the Pairs deck: plots of `PairsData` and diagrams, styled by `assets/pairs/pairs.css`.
-- Those marked "schematic" show a shape, not measured values.

module Slides.Examples.PairsFigures where

open import Data.Bool using (Bool; if_then_else_)
open import Data.Integer using (+_; -[1+_])
open import Data.List using (List; _∷_; []; map; upTo; take; _++_; concatMap)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Nat using (ℕ; _+_; _∸_; _*_; _≡ᵇ_; _≤ᵇ_; _/_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational using (ℚ)
open import Data.String using (String) renaming (_++_ to _++ˢ_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Slides.Deck.Anim using (Anim; frame′; frames; liftDia; _⨾_)
open import Slides.Deck.DSL using (•_; _>>_; fromString; fromNat; isStringString; numberNat; tt)
open import Slides.Diagram.Convenience hiding (cat)
open import Slides.Diagram.Names using (dangling)
open import Slides.Diagram.Style using (dashed)
open import Slides.Examples.PairsData
open import Slides.Plot.Data using (decimal)
open import Slides.Plot.Mark hiding (steps)
open import Slides.Plot.Render
open import Slides.Scalar.Model.Rat using (ι)

------------------------------------------------------------------------
-- Vocabulary

-- a flowing arrow: its dashes march along it (`am` crimson, `cy` blue) at phase `ph`
flow : ℕ → String → Style
flow ph col = cls ("flow " ++ˢ col ++ˢ " ph" ++ˢ show ph)

-- one period of a march: the phases `0 … 7`, one frame each
marching : (ℕ → Dia ℕ) → Anim
marching f = frames (map f (upTo 8))

still : Dia ℕ → Anim
still d = frame′ 1 (liftDia d)

-- `d` is shown first; each reveal step then shows the next of the others
build : Dia ℕ → List (Dia ℕ) → List Anim
build d []       = still d ∷ []
build d (e ∷ es) = (still d ⨾ still e) ∷ map still es

-- pieces at `(x , y)` (their top-left corner) of a `w × h` frame, the first one on top
canvas : ℕ → ℕ → List (ℕ × ℕ × Dia ℕ) → Dia ℕ
canvas w h ps = layers w h (map (λ { (x , y , d) → place w h x y d }) ps)

Piece : Set
Piece = ℕ × ℕ × Dia ℕ

-- a label centred on, starting at or ending at `x`, its top at `y`
mid start end : ℕ → String → ℕ → ℕ → String → Piece
mid   size c x y t = x , y , tagged "middle" size t (cls c)
start size c x y t = x , y , tagged "start" size t (cls c)
end   size c x y t = x , y , tagged "end" size t (cls c)

dot : ℕ → String → ℕ → ℕ → Piece
dot r c x y = x ∸ r , y ∸ r , disc r (cls c)

through : String → List (ℕ × ℕ) → Piece
through c ps = 0 , 0 , polyline ps (cls c)

-- two axes with arrow heads, from the origin `(x , y)`, `w` to the right and `h` up
axes : (x y w h : ℕ) → List Piece
axes x y w h = do
  • through "axis" ((x , y ∸ h) ∷ (x , y) ∷ (x + w , y) ∷ [])
  • (0 , 0 , polygon ((x + w , y ∸ 7) ∷ (x + w + 16 , y) ∷ (x + w , y + 7) ∷ []) (cls "axis-head"))
  • (0 , 0 , polygon ((x ∸ 7 , y ∸ h) ∷ (x , y ∸ h ∸ 16) ∷ (x + 7 , y ∸ h) ∷ []) (cls "axis-head"))

-- a vertical title left of an axis, centred on `y`
upright : ℕ → ℕ → ℕ → String → Piece
upright size x y t = x , y , tagged "middle" size t (rotated "-90" (cls "dim"))

-- a card of centred text lines: a title, body lines and a small note; `on` lights it up
infoCard : Bool → (id : String) → ℕ → ℕ → ℕ → ℕ → String → List String → List String → Dia ℕ
infoCard on i w h tsize bsize title body foot =
  named i (framed w h (rounded 18 (cls (if on then "node on" else "node")))
    (topAligned (h ∸ 50)
      (vcat 6 do
        • text tsize title (cls "big")
        • lines bsize body defaultStyle
        • lines 17 foot (cls "dim"))))

------------------------------------------------------------------------
-- Plots

-- a curve through its data points
measured : Style → Maybe String → List (ℚ × ℚ) → List Series
measured s name ps = series (line s ps) name ∷ series (scatter s ps) nothing ∷ []

logN : ℕ → AxisSpec linear
logN decades = axisSpec (ι 0) (ι decades) "log₁₀ N"

-- slide 5
likelihoodPlot : Dia ℕ
likelihoodPlot = render (plot 860 460 (axisSpec (ι 0) (ι 1) "θ") (axisSpec (ι 0) (decimal (+ 12) 1) "L(θ) / maximum") do
  • series (line (colour 1) (curve 1 likelihoods)) (just "dataset A")
  • series (line (colour 2) (curve 2 likelihoods)) (just "dataset B")
  • series (scatter (colour 3) ((decimal (+ 5) 1 , decimal (+ 7066) 4) ∷ [])) (just "same value here"))

-- slide 7: the density, then the fits with 2, 4 and 8 terms
bumpyPlot : List Anim
bumpyPlot = build (upto 0) (map upto (1 ∷ 2 ∷ 3 ∷ []))
  where
    fits : List Series
    fits = do
      • series (line (dashed "4 6" (colour 3)) (curve 2 bumpy)) (just "2 terms")
      • series (line (dashed "12 6" (colour 4)) (curve 3 bumpy)) (just "4 terms")
      • series (line (colour 2) (curve 4 bumpy)) (just "8 terms")
    upto : ℕ → Dia ℕ
    upto k = render (plot 900 460 (axisSpec (ι 0) (ι 1) "x") (axisSpec (ι 0) (decimal (+ 35) 1) "density")
      (series (band (colour 1) (map (λ { (x , y) → x , ι 0 , y }) (curve 1 bumpy))) (just "true density") ∷ take k fits))

-- slide 16: two pairs with one average of x³
cubePlot : Dia ℕ
cubePlot = render (plotAt 860 470 (axisSpec (ι 0) (decimal (+ 14) 1) "x") (axisSpec (ι 0) (decimal (+ 25) 1) "t = x³") topLeft do
  • series (line (colour 3) (map (λ k → decimal (+ (5 * k)) 2 , decimal (+ (125 * (k * k * k))) 6) (upTo 28))) nothing
  • series (hline (dashed "6 6" (colour 3)) (ι 1)) (just "average of x³: 1 for both")
  • series (line (dashed "3 5" (colour 2)) ((ι 0 , ι 0) ∷ (decimal (+ 126) 2 , ι 2) ∷ [])) nothing
  • series (scatter (colour 2) ((ι 0 , ι 0) ∷ (decimal (+ 126) 2 , ι 2) ∷ (decimal (+ 63) 2 , ι 1) ∷ [])) (just "pair (0, 1.26): average x = 0.63")
  • series (scatter (colour 1) ((ι 1 , ι 1) ∷ [])) (just "pair (1, 1): average x = 1"))

-- slide 20
bumpHuntPlot : Dia ℕ
bumpHuntPlot = render (plot 900 470 (axisSpec (ℚ.- ι 1) (ι 3) "true peak position ψ") (axisSpec (decimal (+ 3) 2) (decimal (+ 8) 2) "posterior width")
  (measured (colour 3) (just "multiplying over events") (curve 3 bumpHunt)
   ++ measured (colour 2) (just "MCMC, whole dataset") (curve 2 bumpHunt)
   ++ measured (colour 1) (just "PAIRS") (curve 1 bumpHunt)))
  where import Data.Rational as ℚ

-- slide 21
digitsPlot : Dia ℕ
digitsPlot = render (plot 900 470 (logN 3) (axisSpec (ι 0) (decimal (+ 9) 2) "relative error")
  (series (errors (colour 3) (curve₂ 3 4 digits)) nothing ∷ series (errors (colour 1) (curve₂ 1 2 digits)) nothing ∷ []
   ++ measured (colour 3) (just "trained on single events") (curve 3 digits)
   ++ measured (colour 1) (just "PAIRS") (curve 1 digits)))

-- slide 22 and backup 4: one shade per number of features, light to dark
sizes : List (ℕ × String)
sizes = (1 , "1 feature") ∷ (2 , "4 features") ∷ (3 , "16") ∷ (4 , "64") ∷ (5 , "256") ∷ []

shade : ℕ → Style
shade k = cls ("plot-s1" ++ˢ show k)

featuresPlot : Dia ℕ
featuresPlot = render (plotAt 900 470 (logN 3) (axisSpec (decimal -[1+ 11 ] 1) (decimal (+ 18) 1) "test loss (NLL)") bottomLeft
  (concatMap (λ { (k , name) → measured (shade k) (just name) (curve k featuresNLL) }) sizes))

backbonePlot : Table → Dia ℕ
backbonePlot t = render (plotAt 600 430 (logN 3) (axisSpec (decimal -[1+ 11 ] 1) (ι 4) "test loss (NLL)") bottomLeft
  (map (λ { (k , _) → series (line (shade k) (curve k t)) nothing }) sizes
   ++ map (λ { (k , _) → series (line (dashed "5 5" (shade k)) (curve (k + 5) t)) nothing }) sizes))

-- backup 1
gaussianPlot : Dia ℕ
gaussianPlot = render (plot 900 470 (logN 5) (axisSpec (ℚ.- ι 10) (ι 2) "test loss (NLL)")
  (measured (colour 2) (just "exact posterior") (curve 2 gaussian) ++ measured (colour 1) (just "PAIRS") (curve 1 gaussian)))
  where import Data.Rational as ℚ

-- backup 5: relative error of every strategy, on one logarithmic range; the end-to-end point where
-- there is one
benchmarkPlot : ℕ → (pairs single ten gauss : ℕ) → List (ℚ × ℚ) → Table → Dia ℕ
benchmarkPlot decades p s t g e2e tab = render (plot 440 340 (logN decades) (logAxis (decimal (+ 5) 3) (ι 1) "relative error")
  (measured (colour 5) nothing (curve g tab) ++ measured (colour 3) nothing (curve s tab)
   ++ measured (colour 4) nothing (curve t tab) ++ measured (colour 1) nothing (curve p tab)
   ++ series (scatter (colour 2) e2e) nothing ∷ []))

circlesPlot digitsAllPlot objectsPlot moleculesPlot : Dia ℕ
circlesPlot   = benchmarkPlot 3 1 2 3 4 ((ι 3 , decimal (+ 158) 4) ∷ []) circles
digitsAllPlot = benchmarkPlot 3 1 3 5 6 ((ι 3 , decimal (+ 98) 4) ∷ []) digits
objectsPlot   = benchmarkPlot 2 1 2 3 4 [] objects
moleculesPlot = benchmarkPlot 2 1 2 3 4 [] molecules

-- a legend for several plots: names by colour (backups 4 and 5)
key : List (Style × String) → Dia ℕ
key = hcat 40 ∘ map (λ { (s , t) → segment 30 0 (withClass (maybe′ (_++ˢ " plot-line") "" (Style.cls s)) s) ∥ ↔ 10 ∥ txt 22 t })

sizesKey benchmarkKey : Dia ℕ
sizesKey = key (map (λ { (k , name) → shade k , name }) sizes)
benchmarkKey = key do
  • (colour 1 , "PAIRS")
  • (colour 2 , "end-to-end")
  • (colour 3 , "trained on N = 1")
  • (colour 4 , "trained on N = 1–10")
  • (colour 5 , "fixed-width Gaussian")

-- backup 6
viewsPlot : Dia ℕ
viewsPlot = render (plot 900 470 (axisSpec (ι 0) (ι 2) "log₁₀ N (views given)") (axisSpec (ι 0) (decimal (+ 12) 3) "pixel error (MSE)")
  (measured (colour 1) nothing (curve 1 views)))

-- backup 7
calibrationPlot unbiasedPlot : Dia ℕ
calibrationPlot = render (plot 600 430 (logN 3) (axisSpec (ι 0) (decimal (+ 5) 1) "calibration error")
  (measured (colour 1) (just "circles") (curve 1 calibrationCircles)
   ++ measured (colour 2) (just "digits") (curve 1 calibrationDigits)
   ++ measured (colour 4) (just "3D objects") (curve 1 calibrationObjects)
   ++ measured (colour 5) (just "molecules") (curve 1 calibrationMolecules)))
unbiasedPlot = render (plot 600 430 (axisSpec (ℚ.- ι 1) (ι 3) "true peak position ψ") (axisSpec (decimal (+ 5) 2) (decimal (+ 4) 1) "posterior for θ")
  (series (band (colour 1) (curve₂ 1 2 unbiased)) (just "mean ± width")
   ∷ measured (colour 1) nothing (curve 3 unbiased)
   ++ series (hline (dashed "6 6" (colour 2)) (decimal (+ 2) 1)) (just "truth") ∷ []))
  where import Data.Rational as ℚ

------------------------------------------------------------------------
-- The plane of slides 2 and 25: N against the complexity of one observation (schematic in height;
-- 140 units to a decade of N)

atN : ℕ → ℕ      -- the abscissa of N = 10^(tenths / 10)
atN tenths = 110 + 14 * tenths

plane : List Piece → Dia ℕ
plane pieces = canvas 1000 500 (pieces ++ (do
  axes 110 420 850 380
  map (λ { (k , t) → mid 20 "dim" (atN (10 * k)) 428 t }) ((0 , "1") ∷ (1 , "10") ∷ (2 , "100") ∷ (3 , "1000") ∷ (4 , "10⁴") ∷ (5 , "10⁵") ∷ (6 , "10⁶") ∷ [])
  • mid 24 "" 530 460 "number of observations N"
  • upright 24 50 210 "complexity of one observation"
  • (111 , 300 , rectangle 839 119 (cls "region plum"))
  • (111 , 40 , rectangle (atN 23 ∸ 111) 258 (cls "region blue"))
  • mid 26 "stat plum" 330 340 "sums and histograms"
  • mid 26 "stat blue" 271 145 "neural inference"))

emptyCorner : Dia ℕ
emptyCorner = plane do
  • mid 90 "stat crimson" 692 95 "?"
  • (atN 23 + 4 , 40 , rectangle 513 256 (cls "region open"))

filledCorner : Dia ℕ
filledCorner = plane do
  • dot 11 "point" (atN 50) 390
  • end 22 "big" (atN 50 ∸ 20) 372 "Gaussian, N = 100,000"
  • dot 11 "point" (atN 30) 130
  • start 22 "big" (atN 30 + 20) 112 "images, N = 1000"
  • mid 24 "stat crimson" 481 215 "PAIRS"
  • mid 24 "stat crimson" 760 215 "direction of travel"
  • (atN 23 + 4 , 40 , rectangle 94 256 (cls "region crimson"))      -- tested: up to N = 1000
  • (atN 23 + 4 , 40 , rectangle 513 256 (cls "region crimson"))

------------------------------------------------------------------------
-- Diagrams

-- slide 8: five events as one-hot rows, and their average
histogramDia : Dia ℕ
histogramDia =
  margin 10 10 10 10 (rows′ ∥ ↔ 130 ∥ averaged
    ▹[ cls "am" ] ("rows" ⊢ side east ⇒ "bars" ⊢ side west) ∷ [])
  where
    cellOf : ℕ → ℕ → Dia ℕ
    cellOf b k = framed 52 46 (cls (if b ≡ᵇ k then "node on" else "node")) (txt 22 (if b ≡ᵇ k then "1" else "0"))
    row : ℕ × String → Dia ℕ
    row (b , x) = boxWidth 90 (txt 24 x) ∥ ↔ 20 ∥ hcat 0 (map (cellOf b) (upTo 5))
    rows′ = "rows" ⦂ (vcat 16 (map row ((2 , "x₁") ∷ (1 , "x₂") ∷ (2 , "x₃") ∷ (3 , "x₄") ∷ (2 , "x₅") ∷ []))
                      ⌄[ 14 ] dim 20 "one event, one feature vector")
    bar : ℕ → Dia ℕ      -- an average in tenths
    bar v = txt 20 ("0." ++ˢ show v) ═ ↕ 6 ═ rectangle 60 (v * 38) (cls "b2")
    averaged = "bars" ⦂ ((hcatA bottom 8 (map bar (0 ∷ 2 ∷ 6 ∷ 2 ∷ 0 ∷ [])) ═ segment 350 0 (cls "axis"))
                         ⌄[ 14 ] dim 20 "their average: the histogram")

-- slide 9
simulateDia : Dia ℕ
simulateDia =
  margin 10 10 10 10 (body
    ▹[ cls "cy" ] ("th" ⟶ "sim" ∷ "sim" ⟶ "tsim" ∷ "tsim" ⊢ side east ⇒ "cmp" ⊢ at west 30 ∷ [])
    ▹[ cls "am" ] ("obs" ⟶ "tobs" ∷ "tobs" ⊢ side east ⇒ "cmp" ⊢ at west 70 ∷ []))
  where
    body = hcat 80 do
      • (nodeAs "blue" "th" 110 90 (big 34 "θ") ═ ↕ 170)
      • vcat 80 do
          • nodeAs "blue" "sim" 230 90 (txt 26 "simulated data")
          • nodeAs "crimson" "obs" 230 90 (txt 26 "observed data")
      • vcat 80 do
          • nodeAs "blue" "tsim" 190 90 (txt 26 "summary")
          • nodeAs "crimson" "tobs" 190 90 (txt 26 "summary")
      • nodeAs "plum" "cmp" 180 90 (txt 26 "compare")

-- slide 13: the Deep Set
pipelineDia : ℕ → Dia ℕ
pipelineDia ph =
  margin 10 0 10 0
    (body ▹[ flow ph "cy" ] (do
              • "p1" ⟶ "t1"; • "p2" ⟶ "t2"; • "pn" ⟶ "tn"
              • "t1" ⊢ side east ⇒ "mean" ⊢ at west 38
              • "t2" ⊢ side east ⇒ "mean" ⊢ side west
              • "tn" ⊢ side east ⇒ "mean" ⊢ at west 62)
          ▹[ flow ph "am" ] ("mean" ⟶ "q" ∷ "N" ⟱ "q" ∷ []))
  where
    elements = vcat 40 do
      • node "p1" 80 56 (txt 24 "x₁")
      • node "p2" 80 56 (txt 24 "x₂")
      • node "pn" 80 56 (txt 24 "x_N")
    networks = vcat 40 do
      • nodeAs "blue" "t1" 100 56 (txt 24 "t")
      • nodeAs "blue" "t2" 100 56 (txt 24 "t")
      • nodeAs "blue" "tn" 100 56 (txt 24 "t")
    pool = "mean" ⦂ (disc 58 (cls "node crimson") ⊙ big 22 "average")
    body =
        elements ⌄[ 15 ] dim 19 "observations"
      ∥ ↔ 90 ∥ networks ⌄[ 15 ] dim 19 "same network"
      ∥ ↔ 130 ∥ pool ⌄[ 15 ] dim 19 "one vector"
      ∥ ↔ 100 ∥ ("N" ⦂ txt 26 "N") ⌃[ 60 ] nodeAs "plum" "q" 220 80 (txt 26 "posterior for θ")

-- slide 14 (schematic): memory grows with N and meets the limit of one GPU at N = 520 units
memoryDia : Dia ℕ
memoryDia = canvas 1000 480 do
  • dot 10 "point" 590 180
  • through "trend crimson dashed" ((590 , 180) ∷ (860 , 45) ∷ [])
  • through "trend" ((110 , 420) ∷ (590 , 180) ∷ [])
  • through "limit" ((110 , 180) ∷ (950 , 180) ∷ [])
  • start 24 "big" 125 143 "memory of one GPU"
  • start 24 "stat crimson" 690 200 "does not fit"
  axes 110 420 850 380
  • mid 24 "" 530 435 "N, observations in each training dataset"
  • upright 24 60 230 "training memory"

-- slide 15: one reveal step lights the next stage
stagesDia : (ℕ → Bool) → ℕ → Dia ℕ
stagesDia lit ph =
  margin 10 20 10 20
    (hcat 45 (do
        • infoCard (lit 1) "st1" 330 210 32 24 "1  Pretrain" ("learn what to keep" ∷ "on sets of 1 and 2" ∷ []) []
        • infoCard (lit 2) "st2" 330 210 32 24 "2  Freeze and cache" ("average the features" ∷ "of large sets, once" ∷ []) []
        • infoCard (lit 3) "st3" 330 210 32 24 "3  Finetune" ("only the posterior head," ∷ "on (average, N)" ∷ []) [])
     ▹[ flow ph "am" ] ("st1" ⟶ "st2" ∷ "st2" ⟶ "st3" ∷ []))

stageActs : ℕ → List Anim
stageActs ph = build (stagesDia (_≡ᵇ 0) ph) (map (λ k → stagesDia (_≡ᵇ k) ph) (1 ∷ 2 ∷ 3 ∷ []))

-- slide 19
scaleDia : Dia ℕ
scaleDia = canvas 1060 400 do
  • mid 30 "stat blue" 160 10 "exact"
  • mid 30 "stat" 530 10 "approximate"
  • mid 30 "stat crimson" 900 10 "fails"
  • dot 13 "point blue" 160 90
  • dot 13 "point" 530 90
  • dot 13 "point crimson" 900 90
  • through "axis" ((40 , 90) ∷ (1020 , 90) ∷ [])
  • (0 , 140 , nodeAs "blue" "s1" 320 200 (words ("Exponential family" ∷ "given θ and ψ" ∷ []) "a few sums are enough"))
  • (370 , 140 , node "s2" 320 200 (words ("Smooth but" ∷ "complicated" ∷ []) "more features, smaller error"))
  • (740 , 140 , nodeAs "crimson" "s3" 320 200 (words ("Uniform(0, θ)" ∷ []) "the maximum matters"))
  where
    words : List String → String → Dia ℕ
    words ls foot = lines 28 ls (cls "big") ═ ↕ 14 ═ dim 21 foot

-- slide 23: GPU-hours on a logarithmic axis, 90 units to a decade from 1 hour up (paper Table 12)
computeDia : Dia ℕ
computeDia = canvas 1000 490 (do
    bar 200 "b2" 85 "8.8" "PAIRS"
    bar 340 "b1" 207 "202" "end-to-end"
    bar 620 "b2" 150 "47" "PAIRS"
    bar 760 "b1" 314 "3,119" "end-to-end"
    • mid 26 "big" 330 448 "circles"
    • mid 26 "big" 750 448 "digits"
    • mid 30 "stat crimson" 260 215 "23 × less"
    • mid 30 "stat crimson" 660 150 "67 × less"
    • start 22 "dim" 10 10 "GPU-hours, logarithmic axis"
    concatMap grid′ ((0 , "1") ∷ (1 , "10") ∷ (2 , "100") ∷ (3 , "1,000") ∷ []))
  where
    bar : ℕ → String → ℕ → String → String → List Piece
    bar x c h v name = do
      • (x , 410 ∸ h , rectangle 120 h (cls c))
      • mid 24 "big" (x + 60) (410 ∸ h ∸ 38) v
      • mid 21 "dim" (x + 60) 416 name
    grid′ : ℕ × String → List Piece
    grid′ (k , t) = do
      • end 20 "dim" 100 (410 ∸ 90 * k ∸ 15) t
      • through "gridline" ((110 , 410 ∸ 90 * k) ∷ (970 , 410 ∸ 90 * k) ∷ [])

-- slide 24 (schematic, both axes logarithmic): 1/√N meets a constant error
precisionDia : Dia ℕ
precisionDia = canvas 1000 480 do
  • dot 11 "point" 614 260
  • through "trend" ((110 , 80) ∷ (950 , 380) ∷ [])
  • through "trend crimson" ((110 , 260) ∷ (950 , 260) ∷ [])
  • start 26 "stat blue" 300 100 "posterior width, 1/√N"
  • start 26 "stat crimson" 130 270 "error of an imperfect summary"
  • (614 , 40 , rectangle 336 379 (cls "region crimson"))
  • mid 24 "" 782 190 "the summary limits us"
  axes 110 420 850 380
  • mid 24 "" 530 435 "N"
  • upright 24 60 230 "size of the uncertainty"

-- backup 2: the first `k` links lit
chainDia : ℕ → ℕ → Dia ℕ
chainDia k ph =
  margin 10 20 15 20
    (hcat 45 (do
        • infoCard (1 ≤ᵇ k) "c1" 330 190 30 24 "N = 1" ("the true feature is a" ∷ "function of the learned one:" ∷ "t* = g(t)" ∷ []) []
        • infoCard (2 ≤ᵇ k) "c2" 330 190 30 24 "N = 2" ("g(a) + g(b) = h(a + b)," ∷ "so g is affine" ∷ []) []
        • infoCard (3 ≤ᵇ k) "c3" 330 190 30 24 "every N" ("affine maps pass" ∷ "through averages" ∷ []) [])
     ▹[ flow ph "am" ] ("c1" ⟶ "c2" ∷ "c2" ⟶ "c3" ∷ []))

chainActs : ℕ → List Anim
chainActs ph = build (chainDia 0 ph) (map (λ k → chainDia k ph) (1 ∷ 2 ∷ 3 ∷ []))

-- Every edge refers to a name that is declared; a misspelling stops the deck from typechecking.
_ : dangling histogramDia ≡ []
_ = refl
_ : dangling simulateDia ≡ []
_ = refl
_ : dangling (pipelineDia 0) ≡ []
_ = refl
_ : dangling (stagesDia (_≡ᵇ 0) 0) ≡ []
_ = refl
_ : dangling (chainDia 0 0) ≡ []
_ = refl
