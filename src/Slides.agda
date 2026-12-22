{-# OPTIONS --safe --without-K #-}

-- A map of the library, bottom to top.  A layer depends only on those listed before it.
--
--   Container.*          free monads over containers, handlers, sums, lowering; the algebra shared by all
--   Semantics.*          meanings that depend on no syntax: behaviours, images, FRP
--   Slides.Scalar.*      theories of space, time and coupling, and their models (ℕ, ℚ)
--   Slides.Trig, .Trig.* sine and cosine of rational turns, exactly folded then approximated (stdlib only)
--   Slides.Math          formulas: a free monad with identifiers as variables, printed to LaTeX
--                        (`Math.Names`: the Greek letters as formulas)
--   Slides.Text          the one tree of styled text, for prose and for labels (math runs from Math)
--                        (`Text.Md`: `md "a *b* %m"`, markup in a string and typed holes)
--   Slides.Diagram.*     diagrams: a free monad of layout operations over a scalar; layout, size, laws
--   Slides.Three.*       3D solids and views (by Trig), compiled to diagrams
--   Slides.Scene.*       time: scenes and their readings (events, samples, frames)
--   Slides.Program.*     a scene that waits for input: the Moore machine, navigation
--   Slides.Deck.*        content, the authoring DSL, the deck as a scene of scenes; `Deck.Resources` reads
--                        the figures a talk uses (the driver checks them)
--   Slides.Prelude       the one import for writing a deck: DSL, `Talk`, diagram operators (re-exports only)
--   Slides.Plot.*        plots: marks in data coordinates, lowered to `Dia ℕ`; animated plots (Deck.Anim)
--   Slides.Backend.*     HTML rendering, reveal.js and plain pages, the shipped animation format
--   Slides.Examples.*    decks that exercise the above; `docs/Objects.md` says how the objects relate
module Slides where
