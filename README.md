# agda-slides

Scientific slide decks, diagrams and animations as small typed languages in Agda
(`--safe --without-K`).  Each language is a free monad over a container and its meaning is an
algebra, so layouts, animations and navigation come with proved laws.  Decks render to reveal.js
and to standalone HTML.

```agda
open import Slides.Prelude
open import Slides.Math using (_≡_; _*_; _^_)

demo : Talk
demo = do
  slide do
    heading 1 "Slides in Agda"
    md "a *free-monad* DSL, checked by `agda`"
    pause
    bullets do
      "typed decks"
      "verified laws"
  background "#1b3a4b" ⊳ page "Pauses work inside columns" do
    columns do
      "left, at once"
      pause
      "left, a step later"
      column
      md "math: %m" ("E" ≡ "m" * "c" ^ 2)
  page "A diagram" do
    diagram "flow" 60 (hcat 60 (do
        • node "a" 120 50 (txt 20 "data")
        • node "b" 120 50 (txt 20 "fit"))
      ▹[ cls "flow" ] do
        • "a" ⟶ "b")
```

## Writing a deck

`open import Slides.Prelude` is the one import.  A deck is a `Talk`, a list of slides, and a slide a
`Body`, a list of blocks and `pause`s, so `do` is list append and needs no instances.  A string literal
or an `md` alone on a line is a paragraph (in `bullets do`, a bullet).  Any other list (a diagram row,
edges, acts, layers, table lines, the slides of a stack) is written the same way with `•` before each
line; a `do` that is not last in its expression goes in parentheses.

| to write | form |
|---|---|
| a slide, a titled slide, a vertical stack | `slide body`, `page "Title" body` (opens with a level-2 heading), `stack body do` with a `• body` line per slide below |
| options for a slide, a section | `background "#222" & transition "zoom" ⊳ slide body`; `⊳` applies to a whole talk, a slide's own options win |
| reveal step by step | `pause` (also inside `columns`, `box`, `fragment`; there it hides the rest of that body) |
| lists | `bullets do` one item per line; also `incremental` (one item per step), `numbered`, `numberedIncremental`; sub-bullets `item "text" do …` (numbered: `itemNumbered`); for computed texts, `bullets (map leaf ts)` |
| columns | `columns do …left…; column; …right…`; `columnList [a, b]` for columns computed from data |
| prose with markup | `md "a *b*, **c**, `d`, x_i^2"`, typed holes `%m` (math) `%i` (inline) `%t` (text): `md "see %m" formula` |
| a link | `md "see [the paper](https://…)"`; by hand, `link url text` |
| inline pieces by hand | `"a " ⊕ emph "b" ⊕ cite "Key"` |
| math | `Slides.Math` terms; Greek letters from `Slides.Math.Names`; `raw "\\hbar"` is LaTeX verbatim |
| a style | `fill "#69c" ⋄ stroke "#000"`, `cls "node"`: later wins |
| a row or column in a diagram | `hcat 40 do`, `vcat 40 do` with a `• d` line per part |
| arrows | `d ▹[ cls "flow" ] do` with `• "a" ⟶ "b"` or `• "a" ⊢ side east ⇒ "b" ⊢ at west 38` |
| a diagram built up | `diagramSteps "name" 60 w h do` with `• 0 , 0 , layer1`: one reveal step per layer, each placed at `(x , y)` |
| a table | `pipeTable do` with `• "method | error"`, `• "ours | 0.1"` (outer pipes and a `\|---\|` line are optional), cells read like `md`, and a ragged row does not typecheck ("unsolved meta" at the call); `table`/`tableFromColumns` take `Vec`s of `Text` and tint `hl` rows or columns |
| a diagram node | `node "id" w h content`, `nodeAs "blue" "id" w h content` (class `node blue`), `rect w h` |
| an animation | `animate "name" 60 400 act`; several acts `animateActs "name" 40 100 do`, one `• act` per line; a value through keys: `keyframes Linear 0 ((6 , 120) ∷ []) leaf` |
| a figure | `figure "plot.svg" "caption"`: the driver stops, naming it, if the file is not next to the deck; likewise a diagram, animation or mount name used twice |
| citations | `cite "Key"` is checked against `Resources` when the deck typechecks |

`Slides.Prelude` exports the diagram operators, shapes, edges and `node`, but not the helper vocabulary (`card`, `cat`, `layers`, `lines`, `dim`, `big`, ...: `open import Slides.Diagram.Convenience using (…)` for those, so a deck may name its own things the same).  It leaves out `Slides.Deck.Anim` (it re-exports the whole moving-scene vocabulary: import
what you use), `Slides.Math` (qualify it) and `Slides.Plot.*`.  `docs/Objects.md`, "Authoring forms",
says what each form is a map into; `SlidesAudit.md` has the reasoning and what is still open.

More: `src/Slides/Examples/` (`Intro` is the smallest deck, `Showcase` uses most features).

## Layers

```
Container   free monads, handlers, container sums, lowering      (the algebra everything reuses)
Scalar      the theories of space, time and coupling; models ℕ and ℚ
Diagram     layouts: beside, above, layers, place; size is derived, never stated
Scene       time: Par, Hold, Delay, Drive; read as events or sampled at a tick
Program     a scene that waits: a Moore machine; navigation and labels
Deck        slides and fragments as one scene of scenes; text, blocks, DSL; `Prelude` to write one
Backend     reveal.js and plain HTML; animations ship as an event list
```

Start with `docs/Objects.md`, which says what each object is and how they relate.  The Agda
modules carry the detail; `make html` renders them with links to `html/`.

## Use

Needs Agda 2.7, the standard library 2.3, agda-categories, the `parsnip` submodule, and
`npm install reveal.js katex @fontsource/fira-code` for the browser output.

```
make check                  typecheck src/ (Agda capped at 2 GB)
make example                build out/intro/ (also: talk plain showcase pairs text plots collider)
make test                   build the golden decks and diff them, closure check, negative and driver tests
make test-negative          programs that must be rejected, and their valid controls
make test-missing-figure    the driver refuses a deck with a missing figure or stylesheet
make emit-intro             build Intro into out/emit-intro while typechecking, with no GHC (see below)
make deck NAME=t MAIN=…     build your own deck into out/t (FILES="my.css photo.jpg" copied too)
make test-browser-all       browser tests (needs Playwright)
make html                   rendered module documentation in html/
```

The default route compiles a deck's `Main` with GHC.  A small deck can instead be written while it is
typechecked (`Slides.Emit`: `emitReveal`, `emitPlain`, with the same checks and messages; see
`emit/IntroEmit.agda`).  It needs the paths of `tee` and `test` in `~/.agda/executables`, the deck's
assets already in the output directory, and `--allow-exec` in the emitting module only.  Large decks
and animations do not fit the 2 GB cap.

`docs/Contributing.md` has the working rules; `plans/TODO.md` lists what is open, including known
bugs (`plans/Audit.md`);
`docs/Dropped.md` lists the theorems of the previous implementation (git tag `legacy`) not yet
restated.
