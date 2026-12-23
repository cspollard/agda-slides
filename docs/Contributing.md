# Working on the library

Design: `docs/Objects.md`.  Open work: `plans/TODO.md`.  Theorems of the previous implementation
that are not yet restated: `docs/Dropped.md`.

## Rules for every change
- **Principled.**  A nontrivial type is a free algebra of a signature, its meanings are folds, and
  its relations to other types are lowerings and homomorphisms.  Prove identity and composition
  laws and general invariants where the structure is stated; generic facts go in `Container.*`,
  never per language.  Derive lemmas from the laws of a theory, not by computing in ℚ; state model
  facts as named hypotheses.
- **No `rewrite`.**  Write proofs as `cong`/`cong₂`/`trans` chains (`congₙ` and `congAt` from
  `Function.Nary.NonDependent` for three or more arguments) or `≡-Reasoning`, or derive
  them from a generic lemma (`pfold-cong`, `tabulate-cong`, ...); use `subst` only where a type
  must change.  `rewrite` hides which equation is used and breaks when terms are restated.  New
  code adds none; code that is touched loses its uses.
- **Small.**  Say a line budget up front.  A change that exceeds it, or adds more than it
  deletes, stops and reports before continuing.
- **Gate.**  `make check` clean (no postulates, no unsolved metas, no instance search in core,
  no `|| true`); for visible changes also build the decks and run `make test`, with goldens
  byte-identical unless the change is about the output.  `make test` builds the decks it compares;
  CI (`.github/workflows/test.yml`) runs `make check` and `make test`, not the browser tests.
  CI keeps the pinned libraries and their checked interfaces (never the project's) in the Actions
  cache, saved again whenever typechecking adds a library module; the pins are in
  `.github/actions/agda/action.yml`.
  **Memory.**  Typechecking stays under 2 GB: the Makefile caps Agda's heap (`AGDA_RTS`, `-M2G`)
  and `check` runs `BATCH` modules to a process.  From scratch (a fresh clone, CI) the library modules
  do not fit too, so `make` runs Agda through `tools/resume.py`, which after a heap failure
  checks the module it was on by itself and goes on, and stops if that module alone does not fit.  Cap direct `agda` calls the same way.  A check too
  big to typecheck moves to run time or a test, as the Collider's `saneTalk` did.
  Do not state facts about rendered ℚ values by `refl` (`log10` under `with` exhausted memory):
  test them by running (`make test-log-axis`).  A change under `assets/`
  updates its golden in the same commit.  A new deck is added to `Backend/Render/Shipped`
  (`tests/check_shipped.py`, in `make test`).  A new `Block` gets its own case in `figuresB` and `namesB`
  (`Deck/Resources.agda`), which have no catch-all.  A change to the authoring vocabulary
  (`Slides.Prelude`, `Deck.DSL`, `Anim`, `Text.Md`) also runs `make test-negative` (its tests use
  the vocabulary and break when a name moves), `make test-missing-figure`,
  `make test-duplicate-name`, `make test-log-axis`, `make test-readme`, `make test-authoring` (all in
  `make test`) and
  `make test-browser-all`.
- **Docs.**  Cite a definition by file and name, never by line number.
- **Report.**  Lines added and deleted per module, check time, the laws proved with their
  statements, anything postulated or deferred.

## Authoring vocabulary
Changes to what a deck author writes (`docs/Objects.md`, "Authoring forms"; the audit that led to
them is `SlidesAudit.md`) keep these rules: instances live only in `Slides.Deck.Literals`; each
command is stated once, for `Body`; an option set is a monoid (`Look`, `Style`); a new form is a
lowering into a type that exists (`md` to `Text`, `keyframes` to `tween`, `flowOf` to `Flow`), not a new
core object; a `do` form is checked by `refl` against its list form in `tests/authoring/DoForms.agda`;
and the examples that use it are ported in the same change, with their goldens unchanged.

## Working in parallel
One agent, one git worktree, one branch off `main`, disjoint files.  Brief an agent with
`docs/Objects.md`, this file and the task.  Give logs and scripts unique names (scratch space is
shared).  A worktree needs a plain copy of `parsnip/src`, not a submodule checkout.

## Tooling
Bash calls cap near two minutes: run long builds in the background with a log.  macOS has BSD
`sed` (use `sed -E`, or Python) and no `timeout`.  `npm install` in `tests/browser` before the
browser tests.  Never `git add -A`.

## The previous implementation
Git tag `legacy` holds it, `legacy-collider` the same plus the Collider deck, and `archive/*`
the abandoned spikes.  Look there only for a theorem listed in `docs/Dropped.md`, with
`git worktree add ../agda-slides-legacy legacy`, and port the statement against the new
definitions; do not copy definitions and do not read it to learn the design.
