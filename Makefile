# Targets: check/html (typecheck, docs), example..labels (build decks to out/), test-* (see each).
# Written for BSD tools (sed -E, no `\?`).
# Agda's heap is capped at 2 GB (-M): it fails with "Heap exhausted" instead of swapping the machine.
# `tools/resume.py` then checks the module it was on by itself and goes on (a fresh clone, or CI,
# checks the library modules too, and long import chains of those do not fit one process).
AGDA_RTS ?= +RTS -M2G -A128m -RTS
AGDA_FLAGS ?=
AGDA ?= python3 $(CURDIR)/tools/resume.py agda $(AGDA_RTS) $(AGDA_FLAGS)

.PHONY: check clean

# Typecheck src/ a batch of modules to an Agda process (one process for all of them outgrows the
# 2 GB heap); executables (`*Main.agda`, `Driver.agda`) need --guardedness and are checked one by one.
BATCH ?= 10
check:
	@mkdir -p _build
	@batches=$$(find src \( -name '*.agda' -o -name '*.lagda.md' \) ! -name '*Main.agda' ! -name Driver.agda | sort | \
	  sed -E 's#^src/##; s#/#.#g; s#\.(agda|lagda\.md)$$##' | \
	  awk '(NR - 1) % $(BATCH) == 0 { n++; f = "_build/Everything" n ".agda"; print "module Everything" n " where" > f; print f } { print "import " $$0 > f }'); \
	for b in $$batches; do $(AGDA) -i _build $$b || exit 1; done
	@for f in $$(find src -name '*Main.agda' -o -name Driver.agda); do $(AGDA) $$f || exit 1; done

.PHONY: html
# One process for all modules (each page is written once), so a smaller allocation area to fit the cap.
html: AGDA_RTS = +RTS -M2G -A16m -RTS
html:
	@mkdir -p build
	@(echo "{-# OPTIONS --guardedness #-}"; echo "module Everything where"; for f in $$(find src -name '*.agda' | sort); do \
	    echo "import $$(echo $${f#src/} | sed -E 's#/#.#g; s#\.agda$$##')"; done) > build/Everything.agda
	$(AGDA) --html --html-dir=html -i build build/Everything.agda

# All executables share one compile directory, so the library is compiled by GHC once.
GHCFLAGS ?= -O0
GHCJOBS ?= -j
BUILD_DIR = _build/ghc
# `-package-env=-`: ignore the user's GHC package environment (`cabal install --lib` writes one), which
# hides the packages it does not list; the generated code needs only those GHC ships.
COMPILE = $(AGDA) --compile --compile-dir=$(BUILD_DIR) --ghc-flag=-package-env=- --ghc-flag=$(GHCFLAGS) --ghc-flag=$(GHCJOBS)

# What the standalone (plain) decks need next to index.html.
PLAIN_FILES = assets/plain.css assets/plain.js assets/animation.js assets/slides.css assets/plot.svg

# Compile executable module $(1), run it with arguments $(2).
define run-main
$(COMPILE) $(1)
$(BUILD_DIR)/$(basename $(notdir $(1))) $(2)
endef

clean:
	find . -name '*.agdai' -delete
	rm -rf MAlonzo _build out build html

# REVEAL points at an unpacked reveal.js distribution (`npm install reveal.js`).
REVEAL ?= $(CURDIR)/node_modules/reveal.js
KATEX  ?= $(CURDIR)/node_modules/katex
FIRA   ?= $(CURDIR)/node_modules/@fontsource/fira-code

# A new deck needs no recipe of its own: its `Main` writes to out/NAME and
#   make deck NAME=mytalk MAIN=src/Slides/Examples/MyTalkMain.agda FILES="my.css photo.jpg"
# copies the standard assets and FILES there, links reveal.js and runs it.  The driver refuses to
# write a deck whose figures, stylesheets or scripts are not there.
ASSETS = assets/*.css assets/*.js assets/*.svg

.PHONY: deck test-deck
deck:
	@[ -n "$(NAME)" ] && [ -n "$(MAIN)" ] || { echo "usage: make deck NAME=mytalk MAIN=path/to/MyTalkMain.agda [FILES=...]"; exit 1; }
	mkdir -p out/$(NAME) $(BUILD_DIR)
	ln -sfn $(REVEAL) out/$(NAME)/reveal
	cp $(ASSETS) $(FILES) out/$(NAME)/
	$(call run-main,$(MAIN))

# The generic target builds a deck that has no golden.
test-deck:
	rm -f out/tensor/index.html
	$(MAKE) deck NAME=tensor MAIN=src/Slides/Examples/TensorMain.agda
	test -s out/tensor/index.html

# Single-backend decks: Intro (out/intro), TextDemo (out/text), Talk (reveal: out/talk; plain: out/plain).
.PHONY: example talk plain
example:
	mkdir -p out/intro $(BUILD_DIR)
	ln -sfn $(REVEAL) out/intro/reveal
	cp assets/slides.css assets/animation.js out/intro/
	$(call run-main,src/Slides/Examples/IntroMain.agda)

.PHONY: text
text:
	mkdir -p out/text $(BUILD_DIR)
	ln -sfn $(REVEAL) out/text/reveal
	cp assets/slides.css assets/animation.js out/text/
	$(call run-main,src/Slides/Examples/TextDemoMain.agda)

# A 3D cube for a tensor slide (out/tensor; not a golden).
.PHONY: tensor
tensor:
	mkdir -p out/tensor $(BUILD_DIR)
	ln -sfn $(REVEAL) out/tensor/reveal
	cp assets/slides.css assets/animation.js out/tensor/
	$(call run-main,src/Slides/Examples/TensorMain.agda)

talk:
	mkdir -p out/talk $(BUILD_DIR)
	ln -sfn $(REVEAL) out/talk/reveal
	cp assets/slides.css assets/animation.js assets/plot.svg out/talk/
	$(call run-main,src/Slides/Examples/TalkMain.agda)

plain:
	mkdir -p out/plain $(BUILD_DIR)
	cp $(PLAIN_FILES) out/plain/
	$(call run-main,src/Slides/Examples/PlainMain.agda)

# Intro again, written by the typechecker (`Slides.Emit`), with no GHC: out/emit-intro.  Needs `tee` and
# `test` in ~/.agda/executables.  The interface is deleted so that every run emits and checks again.
# The emitting modules are outside src/, so `check` and `html` never run them.
.PHONY: emit-intro test-emit
emit-intro:
	mkdir -p out/emit-intro
	ln -sfn $(REVEAL) out/emit-intro/reveal
	cp assets/slides.css assets/animation.js out/emit-intro/
	rm -f _build/*/agda/emit/IntroEmit.agdai
	$(AGDA) -i emit emit/IntroEmit.agda

# The emitted files are the driver's, and a failed check is a type error that writes no page.
test-emit: emit-intro
	diff -u tests/golden/intro.index.html out/emit-intro/index.html
	diff -u tests/golden/intro.init.js out/emit-intro/init.js
	mkdir -p out/emit-plain
	cp $(PLAIN_FILES) out/emit-plain/
	rm -f out/emit-plain/index.html _build/*/agda/tests/emit/PlainEmit.agdai
	$(AGDA) -i tests/emit tests/emit/PlainEmit.agda
	diff -u tests/golden/plain.index.html out/emit-plain/index.html
	@for t in "MissingFigure emit-missing missing figure: out/emit-missing/plto.svg" \
	          "DuplicateName emit-duplicate duplicate name: same"; do \
	  set -- $$t; name=$$1; dir=out/$$2; shift 2; mkdir -p $$dir; rm -f $$dir/index.html; \
	  if out=$$($(AGDA) -i tests/emit -i tests/missing-figure tests/emit/$${name}Emit.agda 2>&1); then \
	    echo "FAIL $$name was emitted"; exit 1; \
	  elif echo "$$out" | grep -q "$$*" && [ ! -e $$dir/index.html ]; then echo "ok   $$name stops the emitter"; \
	  else echo "FAIL unexpected: $$out"; exit 1; fi; \
	done

# Plots (Slides.Plot): out/plots.
.PHONY: plots
plots:
	mkdir -p out/plots $(BUILD_DIR)
	ln -sfn $(REVEAL) out/plots/reveal
	cp assets/slides.css assets/plots.css assets/animation.js out/plots/
	$(call run-main,src/Slides/Examples/PlotsMain.agda)

# The same look with the data read from `data/spectrum.csv` (out/plot-data).
.PHONY: plot-data
plot-data:
	mkdir -p out/plot-data $(BUILD_DIR)
	ln -sfn $(REVEAL) out/plot-data/reveal
	cp assets/slides.css assets/plots.css assets/animation.js out/plot-data/
	$(call run-main,src/Slides/Examples/PlotsDataMain.agda)

# Showcase on both backends plus the lowered variants (out/showcase*).
.PHONY: showcase
showcase:
	mkdir -p out/showcase out/showcase-plain out/showcase-lowered out/showcase-still $(BUILD_DIR)
	ln -sfn $(REVEAL) out/showcase/reveal
	cp assets/slides.css assets/animation.js assets/plot.svg out/showcase/
	cp $(PLAIN_FILES) out/showcase-plain/
	cp $(PLAIN_FILES) out/showcase-lowered/
	cp $(PLAIN_FILES) out/showcase-still/
	$(call run-main,src/Slides/Examples/ShowcaseMain.agda)

# The Pairs deck: `pairs` loads reveal.js and KaTeX from a CDN (needs network in the browser);
# `pairs-local REVEAL=...` links a local reveal.js.
PAIRS_FILES = assets/slides.css assets/plots.css assets/animation.js assets/light.css assets/pairs/pairs.css

.PHONY: pairs pairs-local test-pairs
pairs:
	mkdir -p out/pairs $(BUILD_DIR)
	cp $(PAIRS_FILES) out/pairs/
	$(call run-main,src/Slides/Examples/PairsMain.agda,cdn)

pairs-local:
	mkdir -p out/pairs-local $(BUILD_DIR)
	ln -sfn $(REVEAL) out/pairs-local/reveal
	cp $(PAIRS_FILES) out/pairs-local/
	$(call run-main,src/Slides/Examples/PairsMain.agda,local)

# Drive Pairs in a browser (needs `make pairs`; also `pairs-local` if built).
test-pairs:
	cd tests/browser && npm install --silent
	node tests/browser/pairs.mjs out pairs
	@if [ -d out/pairs-local ]; then node tests/browser/pairs.mjs out pairs-local; fi

# The Collider outreach deck (literate Agda): `collider` uses CDNs, `collider-local` links local
# reveal.js, KaTeX and fonts.
COLLIDER_FILES = assets/slides.css assets/animation.js assets/light.css assets/collider/collider.css assets/collider/CMSID.jpg assets/collider/ATLASMS.jpg assets/collider/LHC-FCC.jpg

.PHONY: collider collider-local
collider:
	mkdir -p out/collider $(BUILD_DIR)
	cp $(COLLIDER_FILES) out/collider/
	$(call run-main,src/Slides/Examples/ColliderMain.agda,cdn)

collider-local:
	mkdir -p out/collider-local $(BUILD_DIR)
	ln -sfn $(REVEAL) out/collider-local/reveal
	ln -sfn $(KATEX) out/collider-local/katex
	cp $(COLLIDER_FILES) out/collider-local/
	mkdir -p out/collider-local/fonts
	for w in 400 600 700; do cp $(FIRA)/files/fira-code-latin-$$w-normal.woff2 out/collider-local/fonts/; \
	  echo "@font-face{font-family:'Fira Code';font-weight:$$w;font-display:swap;src:url(fonts/fira-code-latin-$$w-normal.woff2) format('woff2');}"; done > out/collider-local/fira.css
	sed "1s#.*#@import url('fira.css');#" assets/collider/collider.css > out/collider-local/collider.css
	$(call run-main,src/Slides/Examples/ColliderMain.agda,local)

# Decks for the key-binding and label-navigation tests (not goldens).
.PHONY: keys labels test-keys test-labels
keys:
	mkdir -p out/keys $(BUILD_DIR)
	ln -sfn $(REVEAL) out/keys/reveal
	cp assets/slides.css assets/animation.js out/keys/
	$(call run-main,src/Slides/Examples/KeysMain.agda)

labels:
	mkdir -p out/labels $(BUILD_DIR)
	ln -sfn $(REVEAL) out/labels/reveal
	cp assets/slides.css assets/animation.js out/labels/
	$(call run-main,src/Slides/Examples/LabelsMain.agda)

test-keys: keys
	cd tests/browser && npm install --silent
	node tests/browser/keys.mjs out

test-labels: labels
	cd tests/browser && npm install --silent
	node tests/browser/labels.mjs out

# tests/negative/*.agda must be rejected with the message matching their `-- EXPECT: <regex>`;
# tests/negative/controls/*.agda are the valid counterparts and must typecheck.
.PHONY: test-negative
test-negative:
	@for f in tests/negative/*.agda; do \
	  pat=$$(sed -n 's/^-- EXPECT: //p' $$f); \
	  [ -n "$$pat" ] || { echo "FAIL $$f has no EXPECT line"; exit 1; }; \
	  if out=$$($(AGDA) -i tests/negative $$f 2>&1); then \
	    echo "FAIL $$f typechecks but should not"; exit 1; \
	  elif echo "$$out" | grep -q "$$pat"; then echo "ok   $$f is rejected"; \
	  else echo "FAIL $$f failed for another reason:"; echo "$$out"; exit 1; fi; \
	done
	@for f in tests/negative/controls/*.agda; do \
	  $(AGDA) -i tests/negative/controls $$f >/dev/null && echo "ok   $$f typechecks" || { echo "FAIL $$f"; exit 1; }; done

# Numeric checks of Slides.Trig against exact values (slow, so not in `check`).
.PHONY: test-numeric
test-numeric:
	$(AGDA) -i tests/numeric tests/numeric/TrigCheck.agda
	$(AGDA) -i tests/numeric tests/numeric/ThreeCheck.agda

# Build the golden decks, diff them, and run the programs that must be rejected, including the driver
# refusing a missing figure or a duplicate name.  test-browser: headless-Chrome checks.
GOLDEN_DECKS = example text talk plain showcase pairs plots

.PHONY: test test-browser
test: $(GOLDEN_DECKS) test-negative test-missing-figure test-duplicate-name test-log-axis test-readme test-authoring test-deck test-emit
	python3 tests/check_resume.py
	python3 tests/check_closure.py
	python3 tests/check_plain_keys.py
	python3 tests/check_shipped.py
	diff -u tests/golden/intro.index.html out/intro/index.html
	diff -u tests/golden/intro.init.js out/intro/init.js
	diff -u tests/golden/slides.css out/intro/slides.css
	diff -u tests/golden/text.index.html out/text/index.html
	diff -u tests/golden/talk.index.html out/talk/index.html
	diff -u tests/golden/plain.index.html out/plain/index.html
	diff -u tests/golden/showcase.index.html out/showcase/index.html
	diff -u tests/golden/showcase.init.js out/showcase/init.js
	diff -u tests/golden/showcase-plain.index.html out/showcase-plain/index.html
	diff -u tests/golden/showcase-lowered.index.html out/showcase-lowered/index.html
	diff -u tests/golden/showcase-still.index.html out/showcase-still/index.html
	diff -u tests/golden/animation.js out/plain/animation.js
	diff -u tests/golden/plain.js out/plain/plain.js
	diff -u tests/golden/plain.css out/plain/plain.css
	diff -u tests/golden/pairs.index.html out/pairs/index.html
	diff -u tests/golden/plots.index.html out/plots/index.html
	diff -u tests/golden/plots.css out/plots/plots.css
	diff -u tests/golden/pairs.init.js out/pairs/init.js
	diff -u tests/golden/pairs.css out/pairs/pairs.css
	diff -u tests/golden/light.css out/pairs/light.css

test-browser:
	python3 tests/check_reveal.py out/intro/index.html
	python3 tests/check_reveal.py out/talk/index.html
	python3 tests/check_plain.py out/plain/index.html
	python3 tests/check_reveal.py out/showcase/index.html
	python3 tests/check_plain.py out/showcase-plain/index.html
	python3 tests/check_plain.py out/showcase-lowered/index.html
	python3 tests/check_plain.py out/showcase-still/index.html
	node tests/browser/anim.mjs out
	node tests/browser/plain-anim.mjs out

# The page evaluator against the frames Agda computes (`animref` writes the deck and refs.json).
.PHONY: animref test-anim-ref
animref:
	mkdir -p out/animref $(BUILD_DIR)
	cp assets/plain.css assets/plain.js assets/animation.js assets/slides.css out/animref/
	$(call run-main,src/Slides/Examples/AnimRefMain.agda)

test-anim-ref: animref
	cd tests/browser && npm install --silent
	node tests/browser/anim-ref.mjs out

# The driver stops, with a failing exit code, when a deck uses a figure that is not in its output
# directory (`Slides.Driver.checkFigures`): the run must fail, say which, and write nothing.  The
# directory is used by no other target, so an `index.html` in it would be this run's.
.PHONY: test-missing-figure
test-missing-figure:
	@mkdir -p out/missing-figure _build/ghc
	@$(COMPILE) -i tests/missing-figure tests/missing-figure/MissingFigureMain.agda >/dev/null
	@if out=$$($(BUILD_DIR)/MissingFigureMain 2>&1); then echo "FAIL a missing figure was accepted"; exit 1; \
	 elif echo "$$out" | grep -q "missing figure: out/missing-figure/plto.svg" && echo "$$out" | grep -q "missing asset: out/missing-figure/thmee.css" && echo "$$out" | grep -q "adds or hides a fragment" && [ ! -e out/missing-figure/index.html ]; then echo "ok   missing figure, stylesheet and stray fragment stop the driver"; \
	 else echo "FAIL unexpected: $$out"; exit 1; fi

# A log axis with no two whole decades is still labelled inside its range.
.PHONY: test-log-axis
test-log-axis:
	@mkdir -p _build/ghc
	@$(COMPILE) -i tests/output tests/output/LogAxisMain.agda >/dev/null
	@out=$$($(BUILD_DIR)/LogAxisMain); \
	 if echo "$$out" | grep -q '>2</text>' && echo "$$out" | grep -q '>8</text>' && ! echo "$$out" | grep -q '>10</text>'; \
	 then echo "ok   log axis 2..8 is labelled in range"; else echo "FAIL log axis labels"; exit 1; fi

# The example in README.md must typecheck.
.PHONY: test-readme
test-readme:
	python3 tests/check_readme.py $(AGDA) -i src -i _build

# The `do` authoring forms are the list forms (checked by `refl`).
.PHONY: test-authoring
test-authoring:
	$(AGDA) -i tests/authoring tests/authoring/DoForms.agda

# Likewise for a name used twice (a diagram, animation or mount name is an element id).
.PHONY: test-duplicate-name
test-duplicate-name:
	@mkdir -p out/duplicate-name _build/ghc
	@$(COMPILE) -i tests/missing-figure tests/missing-figure/DuplicateNameMain.agda >/dev/null
	@if out=$$($(BUILD_DIR)/DuplicateNameMain 2>&1); then echo "FAIL a duplicate name was accepted"; exit 1; \
	 elif echo "$$out" | grep -q "duplicate name: same" && echo "$$out" | grep -q "duplicate name: twice" && \
	   echo "$$out" | grep -q "duplicate name: d-arrow" && [ ! -e out/duplicate-name/index.html ]; then echo "ok   duplicate names and ids stop the driver"; \
	 else echo "FAIL unexpected: $$out"; exit 1; fi

# Playwright tests on rendered decks: test-playwright (showcase: keys, fragments, config), test-anim
# (intro, needs `make example`), test-plain-anim (needs `make showcase`), test-nav (navigation, both
# backends; needs `make example talk plain showcase`).
.PHONY: test-playwright test-anim test-plain-anim test-nav test-browser-all
test-playwright:
	cd tests/browser && npm install --silent
	node tests/browser/run.mjs out

test-anim:
	cd tests/browser && npm install --silent
	node tests/browser/anim.mjs out

test-plain-anim:
	cd tests/browser && npm install --silent
	node tests/browser/plain-anim.mjs out

test-nav:
	cd tests/browser && npm install --silent
	node tests/browser/nav.mjs out

# Every browser test that needs only local files (test-pairs needs a CDN or `pairs-local`).
test-browser-all: test-browser test-playwright test-anim test-plain-anim test-nav test-keys test-labels test-anim-ref
