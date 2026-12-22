{-# OPTIONS --safe --without-K #-}

-- Prose with light markup and typed holes:
--
--   md "a *free-monad* DSL, checked by `agda`, proving %m" (e)       -- e : Math
--
-- The markup is in the string; a `%` hole is for what must stay typed:
--
--   *x*   emphasis             **x**  strong              `x`  code (taken literally)
--   _x _{xyz}  subscript       ^x ^{xyz}  superscript     a newline is a line break
--   [x](url)    link (`x` is read like any span; `url` is literal, `\c` the character c; a `[`
--               with no `](…)` directly after its label is itself)
--   %m    a `Math`             %i     an `Inline`         %t   a `Text`          %%  a percent sign
--   \c    the character c      (an unmatched `*`, `**` or backtick is itself)
--
-- Spans nest (`**a *b* c**`).  The string is read once into a template of nodes; the type of `md s`
-- is computed from its holes, in document order, as in `Text.Printf`: `Fn Text` of the kinds.  A hole-free
-- string is a `Text`.  The string must be a literal (known when the type is checked).
--
-- Laws (by `refl`, below): `md` reads the markup of `Slides.Text.parse` the same way (links are
-- only in `md` and `mdText`: `parse` keeps their characters), and a hole is the value put in its place.

module Slides.Text.Md where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.Bool.ListAction using (all; any)
open import Data.Char.Base using (Char)
open import Data.Char using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; reverse; length; [_]; map)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just) renaming (map to mapM)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String; fromList; toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (⌊_⌋)

open import Slides.Math using (Math)
open import Slides.Text

data Kind : Set where
  mathK inlineK textK : Kind

⟦_⟧ : Kind → Set
⟦ mathK ⟧   = Math
⟦ inlineK ⟧ = Inline
⟦ textK ⟧   = Text

-- the template: runs, breaks, holes, spans (a span is the wrapper it makes, and its content)
data Node : Set where
  run  : String → Node
  brk  : Node
  hole : Kind → Node
  code : String → Node
  span : (Text → Inline) → List Node → Node

-- the kinds of the holes of a template, in order, in front of `rest`
kinds : List Node → List Kind → List Kind
kinds []              r = r
kinds (run _ ∷ ns)    r = kinds ns r
kinds (brk ∷ ns)      r = kinds ns r
kinds (code _ ∷ ns)   r = kinds ns r
kinds (hole k ∷ ns)   r = k ∷ kinds ns r
kinds (span _ ks ∷ ns) r = kinds ks (kinds ns r)

-- a function from one value per hole to an `R`
Fn : Set → List Kind → Set
Fn R []       = R
Fn R (k ∷ ks) = ⟦ k ⟧ → Fn R ks

-- Reading the string.  `go fuel acc input`: `acc` the pending run, reversed; the fuel is the length
-- of the input, and each step consumes a character, so it is never short.

private
  starts : List Char → List Char → Maybe (List Char)
  starts []       cs       = just cs
  starts (d ∷ ds) []       = nothing
  starts (d ∷ ds) (c ∷ cs) = if ⌊ d ≟ c ⌋ then starts ds cs else nothing

  flush : List Char → List Node → List Node
  flush []  rest = rest
  flush acc rest = run (fromList (reverse acc)) ∷ rest

  cons : List Char → Maybe (List Char × List Char) → Maybe (List Char × List Char)
  cons cs = mapM (λ { (a , b) → cs ++ a , b })

  -- the characters up to the first `d` (`\c` pairs are skipped and kept), and those after it
  closer : List Char → List Char → Maybe (List Char × List Char)
  closer d []              = nothing
  closer d ('\\' ∷ c ∷ cs) = cons ('\\' ∷ c ∷ []) (closer d cs)
  closer d (c ∷ cs)        with starts d (c ∷ cs)
  ... | just rest = just ([] , rest)
  ... | nothing   = cons (c ∷ []) (closer d cs)

  unescape : List Char → List Char
  unescape []              = []
  unescape ('\\' ∷ c ∷ cs) = c ∷ unescape cs
  unescape (c ∷ cs)        = c ∷ unescape cs

  -- after a `[`: the label, the url and the rest, if `](…)` follows the label directly; a label has no
  -- `[` in it, so the one of `[0, 1) and [x](u)` does not swallow the link
  linkParts : List Char → Maybe (List Char × List Char × List Char)
  linkParts cs with closer (']' ∷ []) cs
  ... | just (label , '(' ∷ after) =
    if is-just (closer ('[' ∷ []) label) then nothing
    else mapM (λ { (url , rest) → label , url , rest }) (closer (')' ∷ []) after)
  ... | _                          = nothing

  -- a span `open … close` around the rest, or the opening characters themselves when unclosed
  go : ℕ → List Char → List Char → List Node
  spanOf : ℕ → List Char → List Char → (Text → Inline) → List Char → List Char → List Node
  scripted : ℕ → (Text → Inline) → List Char → List Node
  linked : ℕ → List Char → List Char → List Node

  go zero    acc _   = flush acc []
  go (suc n) acc []  = flush acc []
  go (suc n) acc ('\\' ∷ c ∷ cs) = go n (c ∷ acc) cs
  go (suc n) acc ('\n' ∷ cs)     = flush acc (brk ∷ go n [] cs)
  go (suc n) acc ('%' ∷ '%' ∷ cs) = go n ('%' ∷ acc) cs
  go (suc n) acc ('%' ∷ 'm' ∷ cs) = flush acc (hole mathK ∷ go n [] cs)
  go (suc n) acc ('%' ∷ 'i' ∷ cs) = flush acc (hole inlineK ∷ go n [] cs)
  go (suc n) acc ('%' ∷ 't' ∷ cs) = flush acc (hole textK ∷ go n [] cs)
  go (suc n) acc ('*' ∷ '*' ∷ cs) = spanOf n acc ('*' ∷ '*' ∷ []) strong cs ('*' ∷ '*' ∷ [])
  go (suc n) acc ('*' ∷ cs)       = spanOf n acc ('*' ∷ []) emph cs ('*' ∷ [])
  go (suc n) acc ('`' ∷ cs)       with closer ('`' ∷ []) cs
  ... | just (inner , rest) = flush acc (code (fromList inner) ∷ go n [] rest)
  ... | nothing             = go n ('`' ∷ acc) cs
  go (suc n) acc ('[' ∷ cs)       = linked n acc cs
  go (suc n) acc ('_' ∷ cs)       = flush acc (scripted n sub cs)
  go (suc n) acc ('^' ∷ cs)       = flush acc (scripted n sup cs)
  go (suc n) acc (c ∷ cs)         = go n (c ∷ acc) cs

  spanOf n acc delim mk cs lit with closer delim cs
  ... | just (inner , rest) = flush acc (span mk (go n [] inner) ∷ go n [] rest)
  ... | nothing             = go n (reverse lit ++ acc) cs

  linked n acc cs with linkParts cs
  ... | just (label , url , rest) = flush acc (span (link (fromList (unescape url))) (go n [] label) ∷ go n [] rest)
  ... | nothing                   = go n ('[' ∷ acc) cs

  -- `_x`, `^x` (one character) or `_{…}`, `^{…}`
  scripted n mk []         = []
  scripted n mk ('{' ∷ cs) with closer ('}' ∷ []) cs
  ... | just (inner , rest) = span mk (go n [] inner) ∷ go n [] rest
  ... | nothing             = span mk (go n [] cs) ∷ []
  scripted n mk (c ∷ cs)   = span mk (run (fromList (c ∷ [])) ∷ []) ∷ go n [] cs

template : String → List Node
template s = go (length cs) [] cs
  where cs = toList s

-- the text of a template: each hole takes the next argument; written with a continuation so that the
-- type of the function is `Fn R (kinds ns rest)`, with no `++` on the kinds to reassociate
build : ∀ {R} (ns : List Node) {rest : List Kind} → (Text → Fn R rest) → Fn R (kinds ns rest)
build []                  k = k []
build (run s ∷ ns)        k = build ns (λ t → k (text s ∷ t))
build (brk ∷ ns)          k = build ns (λ t → k (br ∷ t))
build (code s ∷ ns)       k = build ns (λ t → k (codeSpan s ∷ t))
build (hole mathK ∷ ns)   k = λ m → build ns (λ t → k (inlineMath m ∷ t))
build (hole inlineK ∷ ns) k = λ i → build ns (λ t → k (i ∷ t))
build (hole textK ∷ ns)   k = λ x → build ns (λ t → k (x ++ t))
build (span mk ks ∷ ns)   k = build ks (λ x → build ns (λ t → k (mk x ∷ t)))

-- the text, handed to `f` once its holes are filled; `md` is the case `f = id`
mdWith : ∀ {R} → (Text → R) → (s : String) → Fn R (kinds (template s) [])
mdWith f s = build (template s) f

md : (s : String) → Fn Text (kinds (template s) [])
md = mdWith (λ t → t)

-- Without holes, for text that is not a literal (the cells of a table): `%m`, `%i` and `%t` are
-- themselves, so `mdText` is total on any string.  On a hole-free string it is `md`.
written : Kind → String
written mathK   = "%m"
written inlineK = "%i"
written textK   = "%t"

textOf : List Node → Text
textOf []              = []
textOf (run s ∷ ns)    = text s ∷ textOf ns
textOf (brk ∷ ns)      = br ∷ textOf ns
textOf (code s ∷ ns)   = codeSpan s ∷ textOf ns
textOf (hole k ∷ ns)   = text (written k) ∷ textOf ns
textOf (span mk ks ∷ ns) = mk (textOf ks) ∷ textOf ns

mdText : String → Text
mdText s = textOf (template s)

-- the cells of a `|`-separated line, trimmed (`\|` is a bar in a cell): "a | b" is "a" ∷ "b" ∷ []
private
  split : List Char → List Char → List (List Char)
  split acc []                  = reverse acc ∷ []
  split acc ('\\' ∷ '|' ∷ cs)   = split ('|' ∷ acc) cs
  split acc ('|' ∷ cs)          = reverse acc ∷ split [] cs
  split acc (c ∷ cs)            = split (c ∷ acc) cs

  trimL : List Char → List Char
  trimL (' ' ∷ cs) = trimL cs
  trimL cs         = cs

cells : String → List String
cells s = map (λ cs → fromList (reverse (trimL (reverse (trimL cs))))) (split [] (toList s))

-- The rows of a table written one per line, the first the header.  As in markdown the bars around a
-- line are optional (they are read as such only when it has both, so " | b" keeps its empty first
-- cell) and a `|---|:--:|` line under the header is not a row.
private
  unbar : List String → List String
  unbar ("" ∷ c ∷ cs) with reverse (c ∷ cs)
  ... | "" ∷ r = reverse r
  ... | _      = "" ∷ c ∷ cs
  unbar cs = cs

  -- at least three of `-` and `:`, one of them a `-` (so a lone "-" in a cell stays data)
  dashes : List Char → Bool
  dashes cs@(_ ∷ _ ∷ _ ∷ _) = any (λ c → ⌊ c ≟ '-' ⌋) cs ∧ all (λ c → ⌊ c ≟ '-' ⌋ ∨ ⌊ c ≟ ':' ⌋) cs
  dashes _                  = false

  rule : List String → Bool
  rule []       = false
  rule (c ∷ cs) = all (λ x → dashes (toList x)) (c ∷ cs)

tableLines : List String → List (List String)
tableLines []           = []
tableLines (h ∷ [])     = unbar (cells h) ∷ []
tableLines (h ∷ r ∷ rs) = unbar (cells h) ∷ map (λ l → unbar (cells l)) (if rule (unbar (cells r)) then rs else r ∷ rs)

-- Checks
private
  _ : md "a *b* c" ≡ text "a " ∷ emph [ text "b" ] ∷ text " c" ∷ []
  _ = refl

  _ : md "**a *b* c**" ≡ strong (text "a " ∷ emph [ text "b" ] ∷ text " c" ∷ []) ∷ []
  _ = refl

  _ : md "x_i^{23}" ≡ parse "x_i^{23}"
  _ = refl

  _ : md "use `a*b` here" ≡ text "use " ∷ codeSpan "a*b" ∷ text " here" ∷ []
  _ = refl

  -- unmatched markers and escapes are themselves
  _ : plainT (md "2 * 3 \\* 4 100%% `x") ≡ "2 * 3 * 4 100% `x"
  _ = refl

  -- holes, in order, each of its own type
  _ : ∀ m i t → md "a %m b %i c %t" m i t ≡ text "a " ∷ inlineMath m ∷ text " b " ∷ i ∷ text " c " ∷ t ++ []
  _ = λ m i t → refl

  -- a hole inside a span
  _ : ∀ m → md "*see %m*" m ≡ emph (text "see " ∷ inlineMath m ∷ []) ∷ []
  _ = λ m → refl

  _ : md "see [the *paper*](https://x.org), then" ≡ text "see " ∷ link "https://x.org" (text "the " ∷ emph [ text "paper" ] ∷ []) ∷ text ", then" ∷ []
  _ = refl

  _ : ∀ m n → md "[at %m](u) %m" m n ≡ link "u" (text "at " ∷ inlineMath m ∷ []) ∷ text " " ∷ inlineMath n ∷ []
  _ = λ m n → refl

  _ : md "in [0, 1]" ≡ text "in [0, 1]" ∷ []
  _ = refl

  _ : md "[0, 1) and [x](u)" ≡ text "[0, 1) and " ∷ link "u" [ text "x" ] ∷ []
  _ = refl

  _ : md "\\[a](b)" ≡ text "[a](b)" ∷ []
  _ = refl

  _ : md "[a](x_y*z*\\))" ≡ link "x_y*z*)" [ text "a" ] ∷ []
  _ = refl

  _ : cells "ab | c d|\\| e" ≡ "ab" ∷ "c d" ∷ "| e" ∷ []
  _ = refl

  _ : mdText "x *y* %m" ≡ text "x " ∷ emph [ text "y" ] ∷ text " " ∷ text "%m" ∷ []
  _ = refl

  _ : plainT (mdText "50 %time") ≡ "50 %time"
  _ = refl

  _ : tableLines ("| a | b |" ∷ "|---|:--:|" ∷ "| 1 | |" ∷ []) ≡ ("a" ∷ "b" ∷ []) ∷ ("1" ∷ "" ∷ []) ∷ []
  _ = refl

  _ : tableLines (" | b" ∷ "- | 2" ∷ []) ≡ ("" ∷ "b" ∷ []) ∷ ("-" ∷ "2" ∷ []) ∷ []
  _ = refl
