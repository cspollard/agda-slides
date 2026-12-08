# Slides DSL audit: making authoring simpler

Scope: the authoring surface, meaning `Slides.Deck.DSL`, `Content`, `Talk`, `Anim`, `Diagram.Convenience`,
`Slides.Math`, and how the example decks (`Intro`, `Showcase`, `Pairs`, `TitleAnim`, `Plots`) use them.
The internals (containers, scenes, proofs) are out of scope except where they leak into what an author
writes.  This was a read-through, not a measured build: nothing was typechecked or changed, and the
examples were read rather than rebuilt.

## Verdict

The core idea is sound and should not change: bodies, flows and talks are free monoids, `do` is list
append, and the meanings are folds.  The clunkiness is almost all at the **seams**: places where an
internal distinction is exposed to the author, or where the same concept has two spellings.  Fixing
these needs few new abstractions, and mostly *removes* surface.

## What is clunky

### 1. Two vocabularies for one thing (`Body` vs `Flow`)
`heading`, `paragraph`, `code` exist twice: top-level for `Body`, and `Content.heading` etc. for `Flow`
(columns, boxes, fragments).  Authors write `Content.paragraph` inside every column, and `Intro` and
`Pairs` both need `open Content using () renaming (paragraph to p■ …)` to cope.  Showcase's
`columns ( Content.paragraph "left" ∷ Content.paragraph "right" ∷ [])` is typical.

The reason is real: a `Body` has `pause`, a `Flow` does not.  But the author shouldn't pay for it.

**Fix:** make `Body` the one authoring type, nested everywhere (`columns : List Body → Body`,
`box : Text → Body → Body`, `fragment : Body → Body`).  `pause` inside a nested body is then either
defined (reveals within the column) or rejected by a checked variant.  If nested pauses are deferred,
keep `Flow` internal and have the nesting commands take `Body` and fail on a `pause` via a small
decidable check (the same `Found`/`Missing` trick already used for `figure`).  Either way `Content.`
disappears from author code.

### 2. `slide`, `slideWith`, `slideAs`, `stack`, `stackWith` plus `Look`
Five entry points for options that are one record (`background`, `transition`, `label`), and the
options are combined with a hand-written `Look` constructor.  `slideWith (background "#2a2a40") compare`
is fine, but you cannot combine a background and a transition without `look …` or `labelled`.

**Fix:** treat options as a monoid (`Look` already merges `Maybe`s; `_<>_` is a one-liner, like
`TextStyle._<>_`) and have one combinator: `slide (background "#222" <> transition "zoom" <> label "intro") body`,
or with a trailing-option form `body ⟪ background "#222" ⟫`.  Vertical stacks become `slide` of a
non-empty list (`slides b₁ ∷ b₂ …`) or `down`.  This is 5 names to 2.

### 3. Text is a list of `Inline`, and mixed text is a cons chain
`paragraph ("a " ∷ emph "free-monad" ∷ " DSL, checked by " ∷ codeSpan "agda" ∷ [])` is the single
most common ugly pattern, in every deck.  The `∷ … ∷ []` noise is bigger than the content.

**Fix, in two layers.**
1. *Baseline:* an `Inline` concatenation operator with `Text` a monoid under string literals:
   `paragraph ("a " ⊕ emph "free-monad" ⊕ " DSL, checked by " ⊕ codeSpan "agda")`.  No parser, local
   error messages; also the fallback when a hole needs nesting.
2. *One format mechanism, `md`:* markup lives **in the string** (`*bold*`, `` `code` ``, `_x`, `^x`,
   the backslash quoting `Slides.Text.parse` already uses), and `%` **holes** take only what must stay
   typed: `%m` a `Math`, `%i` any `Inline` (so `cite "Moggi91"` is still checked at its call site,
   and bold-inside-math is `%i` of `strong …`).  Example:
   `md "a *free-monad* DSL, checked by `agda`, proving %m" (inlineMath e)`.
   - Implementation: parse the string once into a template (literal runs and holes); the function's type
     is computed from the hole kinds (nested arrows), as in `Text.Printf`.  The stdlib `printf` has a
     fixed directive set and is not extensible, so write our own (about 40 lines).
   - Law, in the project's style: a hole-free `md s` agrees with `parse s` on the shared markup, and
     `md` of a concatenation is `⊕` of the `md`s (a monoid homomorphism on templates).
   - Costs: the format must be a literal; a wrong hole count is a type error on a computed type
     (mitigate with a `Hole` datatype whose names appear in the error); positional holes are hard to
     read past about three, so use them sparingly.
   - No separate "bold hole": bold, code and emphasis are markup in the string.

### 4. Resources are parameters you must thread
`open Checked resources` then `figure "plot.svg" …` is nice for checking, but each deck must declare a
`Resources` record listing every figure and reference, and `figure`/`cite` get implicit-argument proofs
(`{ok : Found …}`).  A typo is caught, but the author maintains a list in parallel with the body.

**Fix:** keep the check (it is a real feature), drop the list-keeping: derive `figures` from a
directory listing at build time (a generated `Resources` module via the Makefile) or collect them from
the deck and verify against the filesystem in the driver.  The `Checked` parameterised module can stay
as an opt-in strict mode.

### 5. Animations and diagrams: the largest ergonomics gap
Compare `Intro`'s `mover`:
```agda
frame′ 1 (beside (spacer (lit x) (lit 0)) (named "box" (rectangle (lit 40) (lit 30) (filled "#69c" defaultStyle))))
```
Problems, in order of cost:

- **`lit` everywhere.**  Animation leaves are diagrams over scalar *terms* (`Sc`), so every constant
  number is wrapped in `lit`.  Authors write `lit 40`, `lit 30`, `lit x`.  `Slides.Deck.Literals`
  already overloads numerals at `Math` and `ℕ`; add `Number Sc` and a static diagram becomes just
  `rectangle 40 30 …`, with `now` the only symbol that is not a literal.  The core stays free of
  instances (the stated rule): the instance lives in `Literals`, which is already "the one place
  instances appear".
- **`frame′`, `frame`, `frames`, `liftDia`, `txt`, `sequence`, `⨾`, `∥`.**  `_∥_` means *beside* in
  `Diagram.Convenience` and *parallel* in `Anim` (`Pairs` and `TitleAnim` rename one: `∥ₛ`).  Rename
  the animation one (`⫽`, `∥ₜ`, `together`) so both can be open at once; this is the most pointless
  collision in the library.
- **Two diagram import paths.**  Authors need `Diagram.Syntax` for `rectangle`/`beside`, `Diagram.Style`
  for `filled`/`defaultStyle`, `Diagram.Convenience` for operators, `Deck.Anim` for `Anim`, `Plot.*` for
  plots.  `Intro`'s imports are 5 lines for a title animation.  See 8 below.
- **Style is positional and verbose.**  `filled "#69c" defaultStyle` / `stroked c defaultStyle`: every
  shape takes a style argument.  Make `Style` a monoid with `fill`, `stroke`, `cls`, `dashed` as
  generators (`fill "#69c" <> thick`) and a default so `rectangle 40 30` alone works (`rectangle w h`,
  with `styled s` as a postfix).  Pairs already moved to "CSS classes for every look", which suggests
  the right default: `cls "node blue"` as the main way and colours as a fallback.
- **Edges are two-level (`"a" ⟶ "b"`, `⊢ side east`, `⇒`, `▹[ style ]`).**  Right idea, keep it, but the
  operator zoo (`⟶ ⟱ ⇒ ⊢ ▹ ▹[ ]`) is a lot to learn.  Doc one canonical form and keep the rest as
  aliases listed once.
- **Pairs shows the real idiom:** `margin`, `⟨ … ⟩ₕ`, `⌃[ ]`, `⦂` (named), `⊙`.  These are good
  because they are positional operators with a clear reading.  The principle to hold: *operators for
  composition, names for leaves*, with no unicode that is not on a standard Agda input.

### 6. Hand-written animation timelines
`TitleAnim` is 250 lines of tick arithmetic: cycles of 50 ticks, ticks 46 and 296 by hand, `pctOf p now`
positions as a percentage of a driver.  `tween`, `Linear` and `pctOf` are a good low-level language, but
authors want **keyframes**:

```agda
animate "mover" (keyframes 0 ⟨ x ↦ 0 ⟩ ⨾ 60 ⟨ x ↦ 120 ⟩) …
```
i.e. "box at x for the first second, then at y over two seconds, easing e".  A `Timeline` of
`(time, value)` pairs with an easing, compiled to the existing `tween`/`drive` scene, adds no new meaning:
it is a lowering, so it fits the "every language is a free algebra and relations are lowerings" principle
in `docs/Objects.md`.  A law for it is natural and small: sampling at a keyframe returns that key.

### 7. Math is a typed term language with heavy qualification
`M.rel M.eq (M.call …)`, `M.juxt`, `M.frac`, `M.idx`, `M.greek M.theta`: correct, and the `Slides.Math`
names are what Pairs uses most heavily (a ten-line `joint` for a single formula).  Everything is
`M.`-qualified because `_≡_`, `_*_`, `_+_` clash with stdlib.

**Fix options, in order of cost:**
1. Add a `math "p(θ, X) = p(θ) ∫ p(ψ) …"` that passes LaTeX through, with the typed `Math` kept for
   when you want composition and substitution (a macro-by-function is exactly what typed terms buy).
   Both go to `Math`: `rawTeX : String → Math` is one more leaf.
2. Short aliases for Greek (`θ ψ ω` as `Math`), shipped in `Slides.Math.Names`, so every deck stops
   redefining `θ = M.greek M.theta` (Pairs does it for 5 symbols).
3. A precedence-aware layer (`_·_` for juxtaposition) so `p(θ) · ∫ …` doesn't need `juxt`.

### 8. Imports are the biggest day-one tax
Authoring a deck needs `Slides.Deck.DSL`, `Talk`, and a pile of others; each example opens 10+ stdlib
modules just for `List`, `Nat`, `String`, `_∷_`, `[]`, `show`, `_++ˢ_`.  `README` shows a 5-line deck
but a first real deck needs 15 import lines, and the examples show it.

**Fix:** one `Slides.Prelude` (or have `Slides.DSL` re-export) that publicly opens: `DSL`, `Talk`,
the diagram operators, the anim vocabulary (with the renamed parallel), `Math` aliases, `List`'s
`_∷_ []` and a list-literal helper (stdlib's `[ a ; b ]`-style notation from `Data.List.Base`).  Core
modules keep their narrow imports (no instance search in core); only the *authoring* prelude is broad.
It is one file, no semantics.

### 9. Lists as the container for "several things"
`bullets ("a" ∷ "b" ∷ [])`, `animate … ((a ⨾ b) ∷ c ∷ [])`, `columns (x ∷ y ∷ [])`.  The closing `∷ []`
is dumb typing.  Pick **one** answer for the whole DSL:
- the stdlib bracket syntax `[ "a" ; "b" ]` (already in `Data.List.Base`, no new code), used
  consistently, or
- variadic `do`-blocks for every container-like command (`bullets do "a"; "b"`), since `Body` is a monoid
  and `do` works on any list: `bullets (do "a"; "b")` with `bullets : Body-of-Text → Block`.

The second is closer to what the DSL already does for slides, and unifies `columns`, `bullets` and
`animate` acts under one pattern.

**Status (devbranch):** the cases that mattered most are gone by other means.  Text lists by `⊕`/`md` (step 5).
`animate` now takes **one** `Anim` (the common case: `animate "x" 60 100 act`); several acts are
`animateActs … (a ∷ b ∷ [])`.  What remains with `∷ … ∷ []` are `bullets`/`incremental`/`columns`/acts.  I tried
the alternatives and did not adopt them: a `do`-block of items needs `IsString (List Text)` plus an `item` wrapper
for every non-literal, no shorter than `∷`; stdlib has no `[ a ; b ]` literal in this version.  The better fix
for `columns` is a separator inside one `Body` (`columns (do …left…; column; …right…)`), but that needs a new
`Item` constructor in the core (`chunks` and its laws match on `Item`), so it is a separate decision.

### 10. Small things
- `bulletBody`, `incrementalBody`, `twoColumn`, `resultsTable`, `sectionSlide`, `titleSlide`, `titled`,
  `titleBody`, `withNotes`: nine "components" that are each a one-line wrapper.  Keep `titleSlide` and
  `titled`, drop the rest or move them to an optional `Slides.Deck.Templates`, so the core vocabulary is
  small and obvious.
- `plain` (`Text` from `String`) is redundant once `Text` has an `IsString` instance (it does).
- `animateBoth` carries a decidable side condition for "equal-length phases"; fine, but its signature
  `(n p ms period acts)` has five positional naturals.  Use a record (`AnimSpec`) with defaults:
  `animate (spec "name" ⟨ width = 60; ms = 400 ⟩) …`.  Positional `animate "mover" 60 400` means nothing
  at a call site.
- `figureWidth src w c` vs `figure`: a `width` option instead of two commands (an instance of #2's
  options-as-a-monoid: `figure "x.svg" "cap" ⟨ 40 % ⟩`).
- `script` and `mount` leak JS into the authoring language; they are the escape hatch, keep them but in
  an `Unsafe`/`Raw` module so that the happy path has none.

## Powerful abstractions worth keeping or growing

The user asked for abstraction "where necessary".  These earn their keep, because they remove author
work rather than add it:

1. **Monoid-valued `do`** (`Body`, `Talk`).  Already there; extend to every collection (see 9).
2. **Options as monoids** (`Look`, `Style`, `Figure` options).  One combinator, `_<>_`, for all.
   Already the model for `TextStyle`.  The unifying idea is "an option set is a monoid with the later
   value winning"; it deletes the `slideWith/slideAs/stackWith` family.
3. **Lowerings as the extension mechanism.**  Keyframes, markdown text and raw math are each a small
   lowering into types that exist (`Anim`, `Text`, `Math`).  No new core object.
4. **Overloaded literals in one module.**  `Literals` is the right place; extend it to `Sc` and to
   `Style` (a string is a CSS class).

## What not to do

- Do not add a second layout engine or an infix-expression DSL for diagrams: the three-operator algebra
  (`∥ ═ ⊙`, with spacers as gaps) is the right size; Pairs uses it fluently.
- Do not make `pause` implicit or magical; the free monoid with `chunks-++` is why it composes.
- Do not move instances into the core.  The memory rule (instance search made typechecking
  exponential) stands; keep every new instance in `Literals`/`Prelude`.
- Do not wrap `Dia` in a builder monad.  Operators on a plain term are already readable in Pairs.

## Recommended order

Ordered by author-visible gain per unit of work, each independently landable and with its own golden
test:

1. **`Slides.Prelude`** and the `∥` rename in `Anim` (#8, #5): ~1 hour, kills import noise and a naming
   collision.  Update `Intro`, `Showcase` and README's example as the proof.
   *Done on `devbranch`:* `src/Slides/Prelude.agda` (re-exports only); `Anim`'s parallel is `∥ₛ` and its
   leaf text `txtL`, so no deck needs `renaming`; `Intro` and `Showcase` ported (their imports shrink to
   `open import Slides.Prelude` plus the few `Anim`/`Math` names).  `make check` and `make test` pass.
   Finding: the prelude exposes Geometry constructors (`at`, `side`, `top`), so a local named `at` clashes
   (`Intro` renamed one).  The README snippet is unchanged (it already uses only the DSL).
2. **`Number Sc` literal instance** and a default `Style` for shapes (#5): removes `lit` and
   `defaultStyle` from nearly every animation example.
   *Done on `devbranch`:* `numberSc` in `Slides.Deck.Literals` (`rectangle 40 30 …`, no `lit`; a ℕ variable still
   needs `lit x`); `Style` is a monoid (`_⋄_`, later wins, with `⋄-idˡ`, `⋄-idʳ`, `⋄-assoc`) with generators
   `fill stroke cls ident dashes anchor`, so `fill "#69c" ⋄ thick 2` replaces `thick 2 (filled "#69c" defaultStyle)`.
   Old `filled`/`stroked` stay.  Not done: style-free shape forms (`rect w h`); every shape still takes a style.
   Cost: the new `fill`/`stroke`/`cls`… are in scope for all decks (ATLAS's record field `fill` renamed).
3. **Options as a monoid** (`Look`, `Style`, width) and the slide-constructor collapse (#2, #10).
   *Done on `devbranch` (looks only):* `Look` is a monoid (`_&_`, later wins; `&-assoc`, `&-idˡ`, `&-idʳ`) that
   acts on talks (`l ⊳ t`, the part's own options win; `⊳-id`, `⊳-&`, `⊳-++` proved in `Deck/Talk.agda`).
   `slide` and `stack` take only a body; `slideWith`, `slideAs`, `stackWith`, `labelled` are gone:
   `background "#222" & transition "zoom" ⊳ slide body`, `label "intro" ⊳ slide body`.  Because `⊳` applies to
   a whole talk, a section shares a background in one line.  Not done: `figureWidth` as a width option, and
   `Style` options (done in step 2).
4. **`Body` for nested content** (#1): the biggest structural change; needs a decision on `pause` in
   nested bodies, and the `columns`/`box`/`fragment` proofs in `Content`/`Render` adapt.  Do after 1-3
   so the wins are visible first.
   *Done on `devbranch`, with a different semantics from the one first proposed.*  Containers take `Body`s
   and `Content.*`/`liftContent`/`Prims` are gone (each command is stated once).  `pause` inside a
   container is **container-local**: it hides the rest of that body only, one step each, in document order.
   Implemented purely in the DSL by `flowOf` (`Deck/Syntax.agda`): a later chunk that shows something becomes
   a nested `fragment`.  Why not the "prefix in document order" rule: a pause would have to hide the rest of
   every enclosing container and its later siblings, i.e. several wrappers per step, which breaks the
   invariant "steps = `.fragment` elements" that `render-fragments`/`ticks-fragments` rest on.  The local rule
   needs no change to `Steps`, `Render` or any proof, and for columns it is the intuitive one (a pause in the
   left column does not hide the right).  Law: `nestSteps`/`flowOf-steps` (`flowSteps (flowOf b) ≡
   chunkSteps (chunks b)`).  `Examples/Nested.agda` checks the counts by `refl`.  Goldens unchanged.
   Not done: a lockstep rule (pauses in sibling columns together).
5. **Text sugar**: `⊕` on `Inline` first, then `md` with typed `%` holes (#3, after the prelude and literals so it builds on both), then the list notation (#9).
   *Done on `devbranch` (`⊕` and `md`; list notation #9 not yet):* `t ⊕ i` appends one `Inline` to a `Text`
   (`"a " ⊕ emph "b" ⊕ " c"`; string literals are both, so no coercion class).  `md` (`Slides/Text/Md.agda`):
   `*emph*`, `**strong**`, `` `code` ``, `_x`/`^x`, `\c`, holes `%m %i %t`, `%%`; the template is read once and the
   type of `md s` is computed from its holes (`Fn`), with a continuation so no `++` on kinds needs
   reassociating.  Checked by `refl` in the module (including `md "x_i^{23}" ≡ parse "x_i^{23}"` and holes inside
   spans).  The ported `Pairs`/`Showcase`/`Intro` goldens are unchanged, so output is identical.  Cost: the
   string must be a literal; a wrong hole count is an error on a computed type (not mitigated yet).
6. **Keyframes** (#6) and **raw / aliased math** (#7): new surface, so after the cleanups, and only
   where a real deck (`TitleAnim`, `Pairs`) shrinks by using them.
   *Done on `devbranch`:* `keyframes e x₀ ((d , x) ∷ …) leaf` (`Deck/Anim.agda`): the parameter `now` through
   values, each stretch under one easing; it is `tween`s in `sequence`, so one key is the tween itself (Intro's
   golden is unchanged) and no keys is `idle`.  The browser reference test checks the page evaluator against
   Agda for a three-key animation (`AnimRef`, `keys`: 53 times agree).  No law of its own: the sampling laws are
   `tween`'s (`move-end` needs `a ≤ b`, so "each key is reached" is not stated for falling keys).  Math: `raw`
   (LaTeX verbatim) already existed, so no new passthrough; `Slides.Math.Names` gives the Greek letters
   (`θ`, `ψ`, `Ψ`, `ω`; no `λ`, a keyword) and `Pairs`/`Showcase` use it.  Not done: a precedence-aware layer
   over `juxt` (#7 option 3).  `TitleAnim`'s hand tick arithmetic was not rewritten with `keyframes`: its
   positions are percentages of a driver across layers, not one parameter's path.
7. **Resource discovery** (#4) last: it touches the Makefile and driver.

   *Done on `devbranch`, by a different route:* no figure list at all.  `figure`/`figureWidth` are plain DSL
   commands; `Slides.Deck.Resources.figuresOf` reads the figure sources off the talk (containers included;
   `figuresOf-++` proved), and `Slides.Driver` stops with `missing figure: <dir>/<src>` and a failing exit
   code before writing anything if one is not a file in the output directory (sources with a `:` are URLs and
   are not checked).  That checks the real thing instead of a list that could itself be stale, so
   `Resources` is now only the bibliography (`Checked R` keeps `cite` and `bibliography`: citation keys are
   still checked when the deck typechecks).  Lost: a typo'd figure is now a build error, not a type error.
   `tests/check_resources.py`, the typecheck-time `MissingFigure` test and the `check-resources` target are
   replaced by `make test-missing-figure` (builds and runs a deck with a bad figure; must fail and write
   nothing).  Not done: a figure's existence is not checked for the lowered/still variants separately (they
   share the output directory).


Acceptance test for every step, in the project's own style: port `Intro`, `Showcase` and one of
`Pairs`/`TitleAnim` and report the line change.  `docs/Contributing.md` already says a layer must
delete more than it adds, and each item above is chosen to do so.  The goldens (`make test`) must stay
green, since none of this changes output.

## Open questions for you

- Is `pause` inside a column/box something you want (reveal within a column), or only at slide level?
  It decides #1.
- Markdown-ish prose (`md "…"`) vs staying fully typed for text: the Agda-native answer is typed, but
  prose is what authors write most, so I recommend the parser and keeping the typed route for citations
  and math.
- Are slides meant for authors who know Agda well, or for people who only learn the DSL?  If the latter,
  the prelude, string literals and keyframes matter more than any operator tidy-up.

## Not done (as of `devbranch`, after step 5 and the `animate` change)

Done: steps 1-7 (resource discovery by driver check), and the `animate` half of #9.  Open, by area:

**Verification**
- After step 7 the whole suite was run: `make check`, `make test`, `make test-negative`, `make test-missing-figure` and `make test-browser-all` (Playwright) all pass.  Steps 1-6 were checked individually only by `make check` and `make test`; `make test-negative` was not run until step 7, and it had been broken since step 1 (`txt` renamed `txtL` in two negative tests): fixed.
- `make test-negative` and `make test-missing-figure` are separate targets, not part of `make test`.
- The Collider deck was ported (`ColliderSlides`) and typechecks; its output has no golden.

**Step 2 leftovers**
- Shapes still take a style argument; there is no style-free form (`rect w h`).
- A ℕ variable in an animation term still needs `lit x` (only numerals are overloaded).
- `fill`, `stroke`, `cls`, ... are now in scope in every deck (names can clash with local ones; ATLAS's `fill` field was renamed).

**Step 3 leftovers**
- `figureWidth` is still a separate command, not a width option.

**Step 4 leftovers**
- `pause` in a container is container-local, not "prefix in document order"; there is no lockstep rule for pauses in sibling columns.
- No `column` separator: `columns` still takes `List Body` (needs a new `Item` constructor in the core).

**Step 5 / #9 leftovers**
- `md`: a wrong hole count is an error on a computed type; no friendlier message.  The format must be a literal.
- `bullets`, `incremental`, `columns` and `animateActs` lists still end in `∷ []`.

**Not started**
- #7 option 3, a precedence-aware layer over `juxt`.
- Step 7: resource discovery (#4).
- #10 small things: the nine component wrappers, `plain`, `AnimSpec` record in place of positional naturals, `script`/`mount` in a `Raw` module.

## Documentation (done)
`README` (a checked example and a "Writing a deck" table), `docs/Objects.md` ("Authoring forms" and the
module list), `docs/Contributing.md` (gate and authoring rules), `plans/TODO.md` (Phase 13, with the open items
above) and the layer map in `src/Slides.agda` describe the new forms.  `Slides.Prelude` also exports `_×_` and
`_,_`, which `Resources` needs.

## Assessment after steps 1-7 (measured, `main` against `devbranch`)

**Size.**  `src/` +797 −325: the library +554 −117 (`Text/Md` 167, `Deck/Talk` +65 of laws, `Deck/Resources`
47, `Diagram/Style` +41, `Deck/Syntax` +40 of `flowOf` and its law, `Driver` +32, `Prelude` 27; `Deck/DSL`
−10 net), the examples +243 −208.  So this was **not** a net deletion, against the rule in
`docs/Contributing.md`: it adds capabilities (nested `pause`, `md`, `keyframes`, the driver check) and
proofs, and the examples did not shrink.

**Five example decks plus three small ones (`Intro`, `Showcase`, `Pairs`, `Talk`, `AnimRef`, `Labels`,
`Plots`), by counting:**

| | main | devbranch |
|---|---|---|
| lines | 933 | 925 |
| import lines | 77 | 70 |
| `∷ []` | 139 | 105 |
| `lit` | 43 | 31 |
| `defaultStyle` | 29 | 19 |
| `Content.` qualifiers | 27 | 0 |
| inline-constructor uses (`emph`, `inlineMath`, ...) | 37 | 14 |
| `slideWith`/`slideAs`/`stackWith`/`labelled` | 10 | 0 |

**What is a concrete improvement.**
- The slide level (`Body`, `Talk`) is now one vocabulary: no `Content.` twins, no five-way slide family,
  options that compose, prose written as prose.  The README's first example is the deck as an author
  thinks of it.  `Pairs` lost 18 of 75 `∷ []` and almost all inline constructors.
- `pause` inside containers is a new capability, not a tidy-up.  Checked by rendering
  `Examples/Nested.agda`: 4 `.fragment` elements, nested as the source is, in document order (which is the
  order both backends step through).  Not browser-stepped; there is no browser test for it.
- Figures: nothing to declare, a real file check; and `Resources` shrank to what is genuinely data.
- Two things the work found that were broken before it: the negative tests (a renamed `txt`, caught only
  because step 7 ran them) and an ATLAS record field that shadowed a new name.

**What did not improve.**  The examples are the same size.  The clunk that remains is not at the slide
level but in the **diagram and animation layers**, which the seven steps barely touched: `Pairs` is 463
lines mostly of diagram code (`card "o1" "node" 14 100 54 (txt 22 "x₁")`: six positional arguments, three
naturals), `TitleAnim` is 250 lines of tick arithmetic, and building a diagram up step by step (the most
common need in a scientific talk) means writing frame lists by hand.  `Prelude`, `⊕` and the literals are
cosmetic next to that.

**Easy gains still available** (each a day or less, none touches the core):
1. `steps : List (Dia ℕ) → …`: reveal a diagram layer by layer, as `Plot.Anim.reveal` already does for
   plots (act k is the overlay of the first k layers).  `diagram`-with-`pause` in effect, from existing
   parts (`frame′`, `liftDia`, `⊙`).
2. Named records or defaults for the positional diagram helpers (`card`, `infoCard`, `place`): 
   `card "o1" 100 54 "x₁"` with class and radius defaulted; a `Node` record with `defaultNode`.
3. List notation / `column` separator / `animateActs` markers (below): the `∷ []` that remains (105).
4. A style-free `rect w h`, `dot r`; `lit` for ℕ variables (a `Coercion` at one place).
5. `make test-negative` and `make test-missing-figure` into `make test` (they broke silently once).

**Is a larger reorganization critical?**  Not to declare slide intentions: that layer is now adequate and
a reorganization of it would buy little.  But there is one structural repetition worth removing, and it is
exactly the kind of thing the categorical machinery is for.  Three separate features cut a free monoid at
markers into a non-empty list of chunks, and each is built, or would be built, by hand:

| | markers | chunks |
|---|---|---|
| slide `Body` | `pause` | the fragments of a slide (`chunks`, `glueMonoid`, proved) |
| `columns` (open item) | `column` | the columns |
| `animateActs` / `animateBoth` (open item) | `click` | the acts (one reveal step each) |

`chunks` with `glueMonoid` and `chunks-isMonoidHomomorphism` is already a proved, generic construction
over `List Item`; stating it once for any item type with a distinguished marker (a `Chunked X`, the free
monoid on `X ⊎ ⊤` modulo cutting) would make the column separator and the animation acts instances of
laws we already have, replace the integer-heavy `animateActs`/`animateBoth` signatures by
`animate "x" 60 400 (do a; click; b)`, and let a diagram be built up with the same `pause` the slide uses.
That is a bounded change (the core `Item` becomes `Item X`, one proof module is generalised), not a
rewrite, and it is the one place where a more abstract formulation makes the user's declaration
*simpler* rather than merely different.

**What the categorical tools do not yet give an author**, and would need a design, not a tidy-up:
behaviours and the Program/FRP layer (`await`, input-driven slides) have no authoring forms at all; the
`Layout → Image` denotation and `mapDia` (a diagram reused at another scale or in another scalar) have
none either.  They are real power, unexposed.  I would not expose them until a deck needs one: an
authoring form should come from a talk someone is writing, as `md` came from `Pairs`.

**Recommendation.**  Keep `devbranch`'s direction.  Do easy gains 1 and 2 next, since they act on where the
remaining friction is.  Then the generic `Chunked X` as one change (marker generalisation, column
separator, click-delimited acts).  Do not start a wholesale reorganization; revisit the unexposed
semantics when a deck asks for them.

## Roadmap (what to do next, in order)

Decided with the user: **Program/FRP and the `Layout → Image` denotation are not to be attacked yet** (no
authoring forms for behaviours, `await`, or `mapDia`-reuse until a deck needs one).  Everything below is
about the diagram/animation layers and the leftovers of steps 1-7.

**A. Easy gains** (items 1, 2 (`node`/`nodeAs`) , 3 (`rect`) and 4 are done on `devbranch`; see the notes after the list; each small, none touches the core; port an example in the same change, goldens
unchanged unless the change is about output):
1. `steps`: reveal a diagram layer by layer (`Plot.Anim.reveal` for diagrams): act *k* is the overlay of
   the first *k* layers.  Also a `diagramSteps name pct layers` command.
2. Defaults for the positional diagram helpers: a `Node` record (`card`, `infoCard`: class, radius,
   size) with `defaultNode`, so `card "o1" 100 54 "x₁"` replaces six positional arguments.
3. Style-free shapes (`rect w h`, `dot r`) and `lit` for ℕ variables (one coercion), then the remaining
   `defaultStyle` in decks.
4. `make test-negative` and `make test-missing-figure` into `make test` (the negative tests broke silently
   once, at step 1, and were found at step 7).
5. `figureWidth` as an option of `figure`; a clearer `md` hole-count error; `AnimSpec` record in place of
   positional naturals in `animate*`; the component wrappers and `script`/`mount` (`#10`).

*Done after the roadmap was written:* (1) `revealLayers w h layers` (`Deck/Anim.agda`) and `diagramSteps`
(DSL): act *k* shows the first *k* layers, later over earlier in a `w × h` frame; a reference test in
`AnimRef` (`layered`, 17 times agree with the page evaluator) and a rendered check (2 acts, rests `[1,2]`).
(2) `node` and `nodeAs` in `Diagram/Convenience`: all 12 `card … "node…" 14 …` calls in `Pairs` (the radius was
always 14) now read `node "o1" 100 54 (txt 22 "x₁")` and `nodeAs "blue" "t1" 100 50 …`; the other 8 `card`
calls use other classes and stay.  `infoCard` was not given defaults (its arguments differ in each use).
(3) `rect w h`; no `dot`, which clashed with a local `dot` in the Collider deck (names in `Convenience` are
in scope in every deck: each new short name risks this).  `lit` for ℕ variables: not done, it needs a
coercion by instance resolution and the gain is small.  (4) `make test` now depends on `test-negative` and
`test-missing-figure`.  Still open in A: item 5.

*More small wins (done):* the thin wrappers `titled`, `titleBody`, `bulletBody`, `incrementalBody`, `twoColumn`,
`resultsTable` and the redundant `plain` are gone (`titleSlide`, `sectionSlide`, `withNotes` stay; `Talk` and
`Showcase` ported, goldens identical); `script` and `mount` moved to `Slides.Deck.Raw` (not in the DSL or the
Prelude); the positional naturals are named in the signatures by `Percent` and `Millis` synonyms
(`animate : String → Percent → Millis → Anim → Body`), which is documentation, not a record: a record needs
every field in Agda (no defaults), so `AnimSpec` would be longer to write than three positionals; `TextDemo`'s
markup text now uses `md`.  *Decided not to do:* `figureWidth` as an option of `figure` (it would be an
options monoid for one field, longer than the second command); `infoCard` defaults (every call differs); a
friendlier `md` error (the message is Agda's, on a computed type, and cannot be customised without a type
that fails on purpose); `lit` for ℕ variables (needs a coercion by instance resolution).

**B (investigated; narrowed).**  *Outcome:* the generic `Chunked X` was **not adopted**; the column separator was
done directly.  Why the premise failed on contact: (i) `columns` needs a *second* marker kind in the same body
(a column's content may itself contain `pause`s), so one marker per body does not model it: typing the two kinds
apart means every command (`heading`, `paragraph`, ...) becomes polymorphic in the marker set, and the
alternatives (an implicit proof of "no stray marker" on every container command) break any helper that takes a
`Body` argument, since the proof does not reduce on a variable; (ii) a stray `column` is harmless (the content
still shows, only unsplit), so one flat `Item` with three constructors is enough; (iii) for animation acts the
items are `Anim` values that would need wrapping (`act a; click; act b`), no shorter than
`animateActs (a ∷ b ∷ [])`; (iv) `chunks` has one user, so stating it generically would be abstraction without a
second instance.  *Done:* `Item` has `column`; `chunks`, `pauses`, `length-chunks`, `chunks-++` skip it;
`columnsOf` and `length-columnsOf` (`Deck/Syntax`); `columns (do …; column; …)` and `columnList` (the old list
form) in the DSL; all `columns` uses in `Intro`, `Pairs`, `Showcase`, `Talk`, `Nested`, `ColliderSlides` ported
(goldens identical; the Collider deck has no golden and was only built).  *Left:* click-delimited acts and
`pause` inside diagrams (use `diagramSteps`/`animateActs`).

**B (original proposal, kept for the record).  One bounded generalisation, `Chunked X`.**  `pause` (slide), the open `column` separator and the
`click` that delimits animation acts all cut a free monoid at a marker into a non-empty list of chunks.
Generalise `Item` to `Item X` with a marker and state `chunks`, `glueMonoid` and
`chunks-isMonoidHomomorphism` once; then the column separator is an instance
(`columns (do …; column; …)`), the acts of `animate` are the chunks of a timeline split at `click`
(`animate "x" 60 400 (do a; click; b)`, replacing `animateActs`/`animateBoth` and their integer
signatures), and a diagram can be built up with the same `pause`.  Cost: one proof module generalised, the
`Item` patterns in `Deck/Syntax`, `Read`, `Program` updated; no change to the renderer.  Do it as one
change, after A, with the generic statement first.

**C. Deferred on purpose.**  Program/FRP authoring (input-driven slides), the `Layout → Image` denotation
and `mapDia` reuse at another scale or scalar; a precedence-aware layer over `juxt` for math; the
"prefix in document order" pause semantics or lockstep sibling pauses (they need several wrappers per
step); a wholesale reorganization (judged not needed).

**D. Standing rule for new forms:** an authoring form comes from a talk someone is writing (as `md` came
from `Pairs`), is a lowering into a type that exists, and ports an example in the same change.

## Review at 17 commits, and a second round of proposals

**Verdict: generally positive, modestly so, and the gains are at the slide level.**  Measured (`main` against
`devbranch`): `src/` +985 −420 (library +644 −140, examples +341 −280, of which about 50 are the new `Nested`
example and about 20 the new reference animations).  On seven example decks (`Intro`, `Showcase`, `Pairs`,
`Talk`, `AnimRef`, `Labels`, `Plots`): lines 933 → 944, imports 77 → 71, `∷ []` 139 → 101, `Content.`
qualifiers 27 → 0, inline-constructor uses 37 → 14, `lit` 43 → 31, `defaultStyle` 29 → 20.  Decks did not get
shorter; they got more regular, with one vocabulary and prose written as prose.  All suites pass, goldens are
byte-identical, and nothing was lost in expressive power (each removed form has a replacement: `columnList`,
`animateActs`, `Checked`'s `cite`, `Deck.Raw`).

**An independent test: a fresh deck written from the README alone** (title, bullets with math, a pipeline
diagram, a layer-by-layer reveal, a keyframed animation, a figure with columns, table and citation; 70 lines).
It typechecked at the second attempt: the only failure was a name clash, `layers`, with a helper that
`Slides.Prelude` exports from `Diagram.Convenience`.  Nothing needed a workaround.

**What that exercise and the example counts show is still clumsy** (measured where possible):

1. **Every slide opens with the same line.**  61 of 71 slides in the examples start `heading 2 "…"`.  A
   `page "Title" (do …)` (a `Talk`, so `background … ⊳ page "T" …` still works) removes it; `slide` stays for
   title-less slides.  Cost: one definition; port the examples.
2. **Duplicate names are silently accepted.**  `diagram "same" … ; diagram "same" …` typechecks and renders,
   though the name is the element id and an animation is looked up by it (a deck's names must be unique).
   Same shape as the missing-figure bug that step 7 fixed: `namesOf : Talk → List String` (like `figuresOf`) and a
   driver check naming the duplicate.  Later, and bigger: derive the name from the slide and block position when
   the author gives none, so `diagram 80 pipeline` and `animate 60 200 act` lose an argument.
3. **Tables are lists of lists of `Text`** (7 uses, each `(("a" ∷ "b" ∷ []) ∷ …)`).  A pipe table,
   `table ("method | error" ∷ "ours | 0.1" ∷ …)`, splitting cells at `|` (each cell through `md` without holes),
   is the same trick as `md`: a lowering into the existing `table`.
4. **The Prelude exports too many short generic names** (`layers`, `cat`, `catE`, `lines`, `big`, `dim`, `card`,
   `bold`, `tagged` ...) and each new name already clashed with a deck once (`dot`, `column`, `fill`, `layers`).
   Curate the Prelude's export from `Diagram.Convenience` (a `using` list of the operators and shape
   constructors) and leave the helper vocabulary to an explicit `open import Slides.Diagram.Convenience`.
5. **`diagramSteps` states the frame twice**: `place 400 60 150 0 d` per layer and `400 60` again for the
   steps.  A layer given as `(x , y , d)` placed by `revealAt w h` states it once.
6. **Still open from before:** `lit x` for an ℕ variable in an animation term; bullet lists and acts still end
   in `∷ []` (101 left, mostly bullets and diagram helper lists).

**Considered and rejected:**  making every string literal at `Text` go through `md` (it removes the `md "…"`
wrapper for hole-free prose, but existing prose contains `*` and `_` that would change meaning, e.g.
`t* = g ∘ t_ω`); auto-wrapping every slide in a title; a default style argument on shapes (needs a second
constructor family, and `rect` already covers the common case).

**Done (round 2, on `devbranch`):** (1) `namesOf`, `duplicates` (`Deck/Resources`) and a driver check
(`duplicate name: x`), `make test-duplicate-name` (in `make test`); no shipped deck had a duplicate.  (2)
`page "Title" body`; all 61 slide openings in the examples ported, goldens identical.  (3) the Prelude no
longer exports `card cat catE layers lines dim big bold tagged boxWidth topAligned hcatA vcatA circle`.  (4)
`pipeTable` (`cells`, `mdText` in `Text/Md`, checked by `refl`; a hole in a cell is dropped); `Talk` and
`Showcase` ported.  (5) `revealAt` and `diagramSteps` taking `(x , y , layer)`; `AnimRef` `layered` ported (the
page evaluator still agrees at 17 times).  The README's example was found stale (it used the old list-form
`columns`) and is fixed and re-checked; `tests/check_readme.py` (`make test-readme`, in `make test`) now typechecks the README's
example.  *Not done:* `lit` for ℕ variables, name auto-derivation, the 101 `∷ []`.

**Ranking by gain over cost:** 2 (silent bug class, tiny), 1 (61 of 71 slides, tiny), 4 (clash bugs, small),
3 (7 uses, small), 5 (small).  None touches the core.  Name auto-derivation (in 2) is the one larger item and
should wait until a deck has enough diagrams for the argument to hurt.
