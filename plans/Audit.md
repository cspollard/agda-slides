# Audit, 2026-12-22

At `6514b0f` (about 18 800 lines in `src/`).  Open items and their order are in `plans/TODO.md`,
"Next"; this file holds the evidence.  "Run" means reproduced here; "read" means found by reading
the source and not reproduced.  It describes the code before proposed changes 1 and 2, which were
made the same day (`plans/TODO.md`), and before change 3 (coverage), made after them.

## State of the gate
| Target | Result |
|---|---|
| `make check` | clean (203 s) |
| `make test-numeric`, `test-browser-all`, `test-pairs`, `html` | pass |
| `make test`, decks freshly built | **fails**: `assets/light.css` gained the `tr.hl` rule in `6514b0f`; `tests/golden/light.css` did not.  It is the last diff, so the earlier ones pass |

`make test` also passed once on stale `out/`: it compares whatever is there and builds nothing.

## What works well
- One free-monad spine with generic laws; the extension retract is proved once.
- No `postulate`, `rewrite`, `TERMINATING` or `trustMe` in `src/`; only the IO modules lack
  `--safe`.
- The page's fragment count is proved against the real renderer, not a mirror of it.
- Server-side HTML escaping goes through one library (parsnip); no author-string injection found
  (read).
- Failures are tested as failures: negative typecheck tests with valid controls, and driver tests
  that require the message and that nothing is written.
- The page's animation evaluator is compared with Agda's frames.
- Authoring: one import, `page`/`columns`/`md`, figures and citations checked, the README example
  typechecked.
- Docs state what is *not* proved (`Scene.Equiv`, `Diagram.Curve`, `docs/Plots.md`).

## What does not work
### The gate is manual
The only workflow publishes `make html`.  No `check`, goldens, negative tests or browser tests run
on push or pull request.  The red `make test` above is the result.

### Bugs a talk can hit
| Bug | Evidence |
|---|---|
| `$` in prose becomes math in reveal (`"costs $5 to $10"`): the math plugin's default delimiters include `$`; the plain backend's do not | run (HTML), read (plugin) |
| An animation label is a `Text` flattened to a markup string and parsed again by `animation.js`: inline math and line breaks come out wrong (`$\alpha_i$` splits at `_`), emphasis and styles are lost.  The frame comparison checks numbers only | read; the reviewer ran `segs` in node |
| A slide `label` used twice gives two elements with that id; `namesOf` omits labels (and `ref-` ids and the derived `name-arrow`, `name-frames`) | run |
| `pipeTable` with outer pipes adds empty columns and prints `---` as a row; `"50 %time"` becomes `"50 ime"` | run |
| CSV drops empty fields, so `1,,3` reads as `(1, 3)`; a row such as `1e-5,2` is skipped silently | run (`refl`) |
| `logAxis` on x is silently linear; a y range holding no whole decade labels ticks outside it (`logAxis 2 8` gives 10 and 100) | read |
| `plain.js` ignores modifiers: Cmd/Alt+Left is swallowed, Shift+Space advances | read |
| `Mark` from `Slides.Prelude` clashes with `Slides.Plot.Mark.Mark` (`Row`, `Column`, `hl` are also newly in every deck's scope) | run |
| `tr.hl` is styled only in `light.css`; other themes and the plain backend show nothing | read |

### Claims wider than the code
- `Render/Shipped` does not list `ColliderSlides`, `PlotsData`, `Nested` or the keys deck, though the
  docs said every shipped deck passes `saneSlide` (wording corrected).
- `revealHash`/`plainHash` (`Backend/Input.agda`) send slide number `n` to `goto n`, which takes a
  step, not a slide.  Nothing uses them.
- `Scene.Digital`'s hypotheses (`PctDigital`, `SidesDia`, `OkDia`) are discharged by no deck.
- `deckM`, `pos`, `deckBeh` and their theorems are used by no backend: only the fragment count
  links the model to the page.  What shows at step `t` is tested, not proved.

### Structure
- The proofs are where the bugs are not.  Every bug above is at a boundary where typed data
  becomes a string or is read from one: markup for JS, `$` for KaTeX, CSV, `|` cells, element ids.
- `figuresB` and `namesB` end in `_ = []`, so a new block that holds a figure or a name is missed
  silently.
- A new deck needs a `Main` and a hand-written Makefile recipe that lists its assets; a missing
  stylesheet or script is not checked.
- Theory keeps growing ahead of users (behaviours, FRP, images, `Digital`), and the newest feature
  (`tableFromRows`) has no deck, golden or test, and adds a second way to write a table.

## Proposed changes to the plan
1. **Green, then automatic.**  Update the golden; make `test` depend on the builds it compares; a
   CI job on push and pull request running `check` and `test`.
2. **Fix the boundaries**, each with a deck or test that shows it: KaTeX delimiters; ship label
   segments (not a markup string) to the page and compare text in `anim-ref` (the old "text tree
   as JSON" item, raised); ids; CSV reports a bad row; log axes work or are rejected.
3. **Every example is checked.**  A script, like `check_closure.py`, that fails when a module under
   `Examples/` with a `Talk` is missing from `Render/Shipped`.
4. **Decide the table API now**, while `tableFromRows` has no users: keep one.
5. **Let talks drive.**  Write the next real talk with the library before adding theory or forms;
   hold S2 and the FRP and image follow-ups until something consumes them.

Not proposed: any reorganisation of the core.
