{-# OPTIONS --safe --without-K #-}

-- A plot as a diagram: the lowering `Plot → Dia ℕ`.  Everything printable is already a `Dia`, so
-- every backend, the layout laws and the animations apply to a plot unchanged.
--
--   +-----------------------------------------+   the whole frame is `width × height`
--   | ylabel                                  |   (`layers`: the size of a plot never depends on
--   |  y ┤ ╌╌╌╌╌╌╌╌╌╌╌╌╌╌ grid ╌╌╌╌╌╌╌╌╌╌╌   |   its data)
--   |    ┤        marks (drawn in order)      |
--   |    └───┬───────┬───────┬───────┬──────  |   axes along the left and bottom edges,
--   |       tick labels            xlabel     |   ticks and labels outside the plot box
--   +-----------------------------------------+
--
-- Data are mapped by two axes (`Slides.Plot.Axis`: ℚ to whole pixels, y flipped), so a value
-- outside the range is drawn on the box edge (lines are clipped there instead).  Marks that are lists of points (lines, polygons) are
-- `Polyline`s, scalar-parametric and so animatable; dots and error bars are one `Path` each.
-- Looks come from CSS classes: `plot-axis`, `plot-grid`, `plot-text`, `plot-s1` … (a series colour).

module Slides.Plot.Render where

open import Data.List using (List; []; _∷_; _++_; map; reverse; foldr; concatMap; upTo; length)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Integer as ℤ using (ℤ; +_)
open import Data.Nat as ℕ using (ℕ; zero; suc; _+_; _∸_; _/_; _*_; _⊔_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational as ℚ using (ℚ; _-_)
import Data.Rational as ℚ
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.String using (String; concat) renaming (_++_ to _++ˢ_)

open import Container.Lowering using (Lowering)
open import Slides.Diagram.Convenience
open import Slides.Diagram.Syntax using (DiagramC)
open import Slides.Diagram.TextMetrics using (textWidth)
open import Slides.Plot.Axis.Rat using (Axis; axisOf; px; flipY)
open import Slides.Plot.Clip using (clipLine)
open import Slides.Plot.Data using (inv)
open import Slides.Plot.Exact using (exactDia)
open import Slides.Scalar.Model.Rat using (ι)
open import Slides.Plot.Log using (log10; tenPow; logMark)
open import Slides.Plot.Format using (trimmed)
open import Slides.Diagram.Style using (Style)
open import Slides.Plot.Mark
open import Slides.Plot.Ticks.Rat using (ticks)

-- how an axis is drawn: at the value, or at its log₁₀ (`lo` and `hi` are then the data values,
-- positive).  The type keeps a logarithmic axis off x, which the marks and ticks do not support.
data Scaling : Set where
  linear logarithmic : Scaling

-- the data range shown on an axis, with its label
record AxisSpec (s : Scaling) : Set where
  constructor mkAxis
  field
    lo hi : ℚ
    label : String

axisSpec : ℚ → ℚ → String → AxisSpec linear
axisSpec = mkAxis

logAxis : ℚ → ℚ → String → AxisSpec logarithmic
logAxis = mkAxis

private
  isLog : Scaling → Bool
  isLog linear      = false
  isLog logarithmic = true

data LegendPos : Set where
  topRight topLeft bottomRight bottomLeft : LegendPos

record Plot : Set where
  constructor plotAt
  field
    width height : ℕ
    {yscaling}   : Scaling
    xaxis        : AxisSpec linear
    yaxis        : AxisSpec yscaling
    legendPos    : LegendPos
    content      : List Series

plot : ∀ {s} → ℕ → ℕ → AxisSpec linear → AxisSpec s → List Series → Plot
plot w h ax ay = plotAt w h ax ay topRight

private
  -- the plot box inside the frame: room at the left for y title and tick labels, below for x tick labels
  mL mT mR fontSize : ℕ
  mL = 92
  mT = 20
  mR = 20
  fontSize = 20

  record Geo : Set where
    field
      W H bw bh : ℕ      -- the frame and the box
      ax ay     : Axis
      xlo xhi ylo yhi : ℚ      -- the ranges as axes see them (y in log space on a log axis)
      ylog xlab : Bool         -- a log y axis; x tick labels and title drawn
      yfrom yto : ℚ            -- the y range in data values
      xlabel ylabel : String
      lpos : LegendPos

  -- the room below the box: tick labels and title, or none (the upper panel of a stack)
  mB : Bool → ℕ
  mB b = if b then 72 else 0

  geo : Bool → Plot → Geo
  geo xl p = record
    { W = W ; H = H ; bw = bw ; bh = bh
    ; ax = axisOf xlo xhi bw
    ; ay = axisOf ylo yhi bh
    ; xlo = xlo ; xhi = xhi ; ylo = ylo ; yhi = yhi
    ; ylog = isLog (Plot.yscaling p) ; xlab = xl
    ; yfrom = AxisSpec.lo (Plot.yaxis p) ; yto = AxisSpec.hi (Plot.yaxis p)
    ; xlabel = AxisSpec.label (Plot.xaxis p) ; ylabel = AxisSpec.label (Plot.yaxis p)
    ; lpos = Plot.legendPos p }
    where W = Plot.width p ; H = Plot.height p
          bw = W ∸ mL ∸ mR ; bh = H ∸ mT ∸ mB xl
          yl = Plot.yaxis p
          xlo = AxisSpec.lo (Plot.xaxis p) ; xhi = AxisSpec.hi (Plot.xaxis p)
          ylg = isLog (Plot.yscaling p)
          ylo = if ylg then log10 (AxisSpec.lo yl) else AxisSpec.lo yl
          yhi = if ylg then log10 (AxisSpec.hi yl) else AxisSpec.hi yl

  -- the style with a class for the kind of mark (what CSS paints: a line is stroked and open, a
  -- region filled, a dot filled)
  kind : String → Style → Style
  kind k s = record s { cls = just (maybe′ (λ c → c ++ˢ " " ++ˢ k) k (Style.cls s)) }

  -- SVG path data
  mv ln : ℕ × ℕ → String
  mv (x , y) = "M" ++ˢ show x ++ˢ " " ++ˢ show y ++ˢ " "
  ln (x , y) = "L" ++ˢ show x ++ˢ " " ++ˢ show y ++ˢ " "

  seg : (ℕ × ℕ) → (ℕ × ℕ) → String
  seg a b = mv a ++ˢ ln b

  -- a filled dot of radius r, as two arcs
  dot : ℕ → ℕ × ℕ → String
  dot r (x , y) = mv (x ∸ r , y) ++ˢ "a" ++ˢ show r ++ˢ " " ++ˢ show r ++ˢ " 0 1 0 " ++ˢ show (2 * r)
                  ++ˢ " 0 a" ++ˢ show r ++ˢ " " ++ˢ show r ++ˢ " 0 1 0 -" ++ˢ show (2 * r) ++ˢ " 0 "

  -- bars of height ± e with caps of half-width c
  bar : ℕ → ℕ × ℕ × ℕ → String
  bar c (x , y₁ , y₂) = seg (x , y₁) (x , y₂) ++ˢ seg (x ∸ c , y₁) (x + c , y₁) ++ˢ seg (x ∸ c , y₂) (x + c , y₂)

  -- a histogram outline: the floor, up to the first height, across, and so on, back to the floor
  outline : ℚ → List ℚ → List ℚ → List (ℚ × ℚ)
  outline floorY []        _  = []
  outline floorY (e ∷ es) hs = (e , floorY) ∷ go e es hs
    where
      go : ℚ → List ℚ → List ℚ → List (ℚ × ℚ)
      go e₀ (e₁ ∷ es′) (h ∷ hs′) = (e₀ , h) ∷ (e₁ , h) ∷ go e₁ es′ hs′
      go e₀ _ _                  = (e₀ , floorY) ∷ []

  -- the whole numbers from `a` to `b` (none when `b < a`)
  decades : ℤ → ℤ → List ℤ
  decades a b = if a ℤ.≤ᵇ b then map (λ i → a ℤ.+ + i) (upTo (suc ℤ.∣ b ℤ.- a ∣)) else []

  _ : (decades (+ 0) (+ 3) ≡ + 0 ∷ + 1 ∷ + 2 ∷ + 3 ∷ []) × (decades (+ 1) (+ 0) ≡ [])
  _ = refl , refl

  -- the ticks of a log axis over the data range `from … to`, as (position, text): the whole decades,
  -- or, when there are not two of them, nice values of the data placed at their logs
  -- (helpers rather than `with`, which would normalise `log10` of the variables)
  pickTicks : List ℤ → List (ℚ × String) → List (ℚ × String)
  pickTicks ks@(_ ∷ _ ∷ _) _     = map (λ k → (k ℚ./ 1) , trimmed 4 (tenPow k)) ks
  pickTicks _              other = other

  logTicks : ℕ → ℚ → ℚ → List (ℚ × String)
  logTicks n from to = pickTicks (decades (ℚ.ceiling (log10 from)) (ℚ.floor (log10 to)))
                                 (map (λ v → log10 v , trimmed 4 v) (ticks n from to))

  module _ (g : Geo) where
    open Geo g

    -- data to frame coordinates
    X Y : ℚ → ℕ
    X x = mL + px ax x
    Y y = mT + flipY ay y

    pt : ℚ × ℚ → ℕ × ℕ
    pt (x , y) = X x , Y y

    put : ℕ → ℕ → Dia ℕ → Dia ℕ
    put = place W H

    lineH : ℕ
    lineH = fontSize * 3 / 2

    inFrame : Dia ℕ → Dia ℕ
    inFrame = put 0 0

    pathOf : String → Style → Dia ℕ
    pathOf d s = inFrame (path W H d s)

    label : String → Dia ℕ
    label t = text fontSize t (cls "plot-text")

    labelAt : String → String → Dia ℕ
    labelAt a t = tagged a fontSize t (cls "plot-text")

    vlabel : String → Dia ℕ
    vlabel t = tagged "middle" fontSize t (rotated "-90" (cls "plot-text"))

    -- a mark is one command of `MarkC`, lowered to a diagram in the frame.  The plot content is a
    -- `List Series`, not a term over `DiagramC ⊕ MarkC` (as a program's content is over `SceneC ⊕ Await`):
    -- a mark is lowered here, with the frame, the axes and the log transform of this very plot
    -- (`Geo`), and a series also carries a legend entry, which is not a diagram command but is
    -- read off all the series together.  `marks` below is the layer these lowerings make.
    renderMark : Lowering MarkC (DiagramC ℕ)
    renderMark (line s ps)      = layers W H (map (λ qs → inFrame (polyline (map pt qs) (kind "plot-line" s))) (clipLine xlo xhi ylo yhi ps))
    renderMark (scatter s ps)   = pathOf (concat (map (λ p → dot 3 (pt p)) ps)) (kind "plot-dot" s)
    renderMark (steps s es hs)  = inFrame (polygon (map pt (outline ylo es hs)) (kind "plot-fill" s))
    renderMark (band s ts)      = inFrame (polygon (map (λ { (x , _ , u) → pt (x , u) }) ts ++ map (λ { (x , l , _) → pt (x , l) }) (reverse ts)) (kind "plot-fill" s))
    renderMark (bars s ts)      = pathOf (concat (map (λ { (x , l , h) → bar 3 (X x , Y l , Y h) }) ts)) (kind "plot-line" s)
    -- the function on frame pixels (in ℚ), through the axes; the curve is cut where it leaves the box
    renderMark (exact s f)      = layers W H (map inFrame (exactDia gx (ι mL) (ι (mL + bw)) (ι mT) (ι (mT + bh)) bw (kind "plot-line" s)))
      where gx = λ xp → ι (mT + bh) - (f (xlo ℚ.+ (xp - ι mL) ℚ.* inv (Axis.ratio ax)) - ylo) ℚ.* Axis.ratio ay
    renderMark (hline s y)      = inFrame (polyline ((mL , Y y) ∷ (mL + bw , Y y) ∷ []) (kind "plot-line" s))
    renderMark (vline s x)      = inFrame (polyline ((X x , mT) ∷ (X x , mT + bh) ∷ []) (kind "plot-line" s))
    renderMark (note x y t)     = put (X x) (Y y ∸ lineH / 2) (labelAt "middle" t)

    -- grid, axes, tick marks and their labels, from the axis ticks
    xs : List ℚ
    xs = ticks 6 (Axis.lo ax) (Axis.hi ax)

    -- y ticks as (position, text)
    yticks : List (ℚ × String)
    yticks = if ylog
      then logTicks (bh / 30 ⊔ 2) yfrom yto
      else map (λ y → y , trimmed 3 y) (ticks (bh / 30 ⊔ 2) ylo yhi)

    ys : List ℚ
    ys = map proj₁ yticks

    grid axes : Style → Dia ℕ
    grid s = pathOf (concat (map (λ x → seg (X x , mT) (X x , mT + bh)) xs ++ map (λ y → seg (mL , Y y) (mL + bw , Y y)) ys)) s
    axes s = inFrame (polyline ((mL , mT) ∷ (mL , mT + bh) ∷ (mL + bw , mT + bh) ∷ []) s)
           ⊙ pathOf (concat (map (λ x → seg (X x , mT + bh) (X x , mT + bh + 5)) xs ++ map (λ y → seg (mL ∸ 5 , Y y) (mL , Y y)) ys)) s

    tickLabels : List (Dia ℕ)
    tickLabels = (if xlab then map (λ x → let t = trimmed 3 x in put (X x) (mT + bh + 8) (labelAt "middle" t)) xs else [])
              ++ map (λ { (y , t) → put (mL ∸ 8) (Y y ∸ lineH / 2) (labelAt "end" t) }) yticks

    titles : List (Dia ℕ)
    titles = (if xlab then put (mL + bw / 2) (H ∸ lineH) (labelAt "middle" xlabel) ∷ [] else [])
           ++ put 16 (mT + bh / 2 ∸ lineH / 2) (vlabel ylabel) ∷ []

    -- a legend entry: a sample of the mark's style, then its name
    sample : Mark ℚ ℚ → Maybe (Dia ℕ)
    sample (line s _)     = just (polyline ((0 , 0) ∷ (20 , 0) ∷ []) (kind "plot-line" s))
    sample (scatter s _)  = just (path 20 12 (dot 3 (10 , 6)) (kind "plot-dot" s))
    sample (steps s _ _)  = just (rectangle 20 12 (kind "plot-fill" s))
    sample (band s _)     = just (rectangle 20 12 (kind "plot-fill" s))
    sample (bars s _)     = just (path 20 12 (bar 3 (10 , 0 , 12)) (kind "plot-line" s))
    sample (hline s _)    = just (polyline ((0 , 0) ∷ (20 , 0) ∷ []) (kind "plot-line" s))
    sample (vline s _)    = just (polyline ((10 , 0) ∷ (10 , 12) ∷ []) (kind "plot-line" s))
    sample (note _ _ _)   = nothing
    sample (exact s _)    = just (polyline ((0 , 0) ∷ (20 , 0) ∷ []) (kind "plot-line" s))

    -- the named entries, as (name, sample)
    entries : List Series → List (String × Dia ℕ)
    entries []                        = []
    entries (series m (just n) ∷ ss) with sample m
    ... | just d  = (n , d) ∷ entries ss
    ... | nothing = entries ss
    entries (series _ nothing ∷ ss)   = entries ss

    entryDia : String × Dia ℕ → Dia ℕ
    entryDia (n , d) = hcat 8 (d ∷ labelAt "start" n ∷ [])

    legendX : ℕ → LegendPos → ℕ
    legendX lw topRight    = mL + bw ∸ lw ∸ 12
    legendX lw bottomRight = mL + bw ∸ lw ∸ 12
    legendX lw topLeft     = mL + 16
    legendX lw bottomLeft  = mL + 16

    legendY : ℕ → LegendPos → ℕ
    legendY lh topRight    = mT + 8
    legendY lh topLeft     = mT + 8
    legendY lh bottomRight = mT + bh ∸ lh ∸ 8
    legendY lh bottomLeft  = mT + bh ∸ lh ∸ 8

    -- the legend, placed in the chosen corner of the box
    legend : List Series → Dia ℕ
    legend ss = put (legendX legendW lpos) (legendY legendH lpos) (vcatA left 4 (map entryDia es))
      where es = entries ss
            legendW = foldr (λ e w → (28 + textWidth fontSize (proj₁ e)) ⊔ w) 0 es
            legendH = length es * (lineH + 4) ∸ 4

    -- the marks, in the frame: the last series on top (`marks-++` in `Slides.Plot.Laws`).  `panel`
    -- splices the list `reverse (markDiasOf ss)` flat into its layers (the events keep the tree of
    -- the diagram, so a nested `marksOf` would change the output); `marksOf` is the same drawings
    -- as one layer, and has the same layout
    markDiasOf : List Series → List (Dia ℕ)
    markDiasOf = map (λ x → renderMark (Series.mark x))

    marksOf : List Series → Dia ℕ
    marksOf ss = layers W H (reverse (markDiasOf ss))

    -- everything, the top layer first: legend, titles, tick labels, axes, marks (the last on top), grid
    layersOf : List Series → List (Dia ℕ)
    layersOf ss = legend ss
                ∷ titles ++ tickLabels ++ axes (cls "plot-axis")
                ∷ reverse (markDiasOf ss) ++ grid (cls "plot-grid") ∷ []

-- the drawings of one panel (`xl`: with x tick labels and title), the top layer first
panel : Bool → Plot → List (Dia ℕ)
panel xl p = layersOf g (map mk (Plot.content p))
  where g = geo xl p
        mk = λ x → record x { mark = if Geo.ylog g then logMark (Series.mark x) else Series.mark x }

-- the marks layer of a panel, for the axes and frame of `p` (its own content is not used)
markDias : Bool → Plot → List Series → List (Dia ℕ)
markDias xl p = markDiasOf (geo xl p)

marks : Bool → Plot → List Series → Dia ℕ
marks xl p = marksOf (geo xl p)

render : Plot → Dia ℕ
render p = layers (Plot.width p) (Plot.height p) (panel true p)

-- a ratio panel: two plots one above the other that share the x axis (the upper one's range, the
-- lower one's label; widths agree, so the boxes line up); the upper has no x labels
withRatio : Plot → Plot → Dia ℕ
withRatio up lo = layers (Plot.width up) (Plot.height up) (panel false up) ═ render lo′
  where lo′ = record lo { width = Plot.width up ; xaxis = axisSpec (AxisSpec.lo (Plot.xaxis up)) (AxisSpec.hi (Plot.xaxis up)) (AxisSpec.label (Plot.xaxis lo)) }

-- the style of the n-th series (a CSS class `plot-s1` … colours it)
colour : ℕ → Style
colour n = cls ("plot-s" ++ˢ show n)
