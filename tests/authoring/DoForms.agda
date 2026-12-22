{-# OPTIONS --safe --without-K #-}

-- The `do` forms of the authoring vocabulary are the list forms: each check is by `refl`.

module DoForms where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.List.Base using (map)

open import Slides.Prelude
open import Slides.Diagram.Convenience using (dim)
open import Slides.Deck.Anim using (_⨾_)
open import Slides.Math.Names using (θ)

-- a string or `md` alone on a line is a paragraph in a body, a bullet in `bullets`
_ : (do "left"; md "a *b* %m" θ) ≡ (do paragraph "left"; paragraph (md "a *b* %m" θ))
_ = refl

_ : (bullets do "a"; md "b %m" θ; "c") ≡ bullets ("a" ∷ md "b %m" θ ∷ "c" ∷ [])
_ = refl

_ : incremental (do "a"; "b") ≡ incremental ("a" ∷ "b" ∷ [])
_ = refl

_ : numbered (do "a"; "b") ≡ numbered ("a" ∷ "b" ∷ [])
_ = refl

_ : (bullets do "one") ≡ bullets ("one" ∷ [])
_ = refl

-- the list forms still take `∷`, and each line is a `leaf`
_ : (bullets do "a"; "b") ≡ bullets (map leaf (("a" ∷ []) ∷ ("b" ∷ []) ∷ []))
_ = refl

-- sub-bullets, at one and two levels
_ : (bullets do item "a" do "b"; "c") ≡ bullets (bullet "a" ("b" ∷ "c" ∷ []) ∷ [])
_ = refl

_ : (bullets do
       item "a" do
         "b"
         item (md "c %m" θ) do
           "d"
       "e")
  ≡ bullets (bullet "a" ("b" ∷ bullet (md "c %m" θ) ("d" ∷ []) ∷ []) ∷ "e" ∷ [])
_ = refl

_ : (numbered do itemNumbered "a" do "b") ≡ numbered (orderedBullet "a" ("b" ∷ []) ∷ [])
_ = refl

-- the marker `•`: any value is a line.  A `do` that is not last in its expression is in parentheses.
_ : hcat 45 (do
      • dim 16 "parameter" ⌃[ 6 ] ("th" ⦂ disc 36 (cls "node blue"))
      • vcat 40 do
          • node "p1" 80 50 (txt 20 "x₁")
          • node "p2" 80 50 (txt 20 "x₂"))
  ≡ hcat 45 ((dim 16 "parameter" ⌃[ 6 ] ("th" ⦂ disc 36 (cls "node blue")))
             ∷ vcat 40 (node "p1" 80 50 (txt 20 "x₁") ∷ node "p2" 80 50 (txt 20 "x₂") ∷ []) ∷ [])
_ = refl

_ : ∀ (d : Dia ℕ) → (d ▹[ cls "flow" ] do
                       • "th" ⟶ "p1"
                       • "th" ⊢ side east ⇒ "p2" ⊢ at west 38)
                    ≡ (d ▹[ cls "flow" ] ("th" ⟶ "p1" ∷ ("th" ⊢ side east ⇒ "p2" ⊢ at west 38) ∷ []))
_ = λ d → refl

_ : ∀ a b c → (animateActs "a" 40 100 do
                 • a ⨾ b
                 • c)
              ≡ animateActs "a" 40 100 ((a ⨾ b) ∷ c ∷ [])
_ = λ a b c → refl

_ : (diagramSteps "b" 60 120 60 do
       • 0 , 0 , rect 100 40
       • 80 , 30 , rect 20 20)
  ≡ diagramSteps "b" 60 120 60 ((0 , 0 , rect 100 40) ∷ (80 , 30 , rect 20 20) ∷ [])
_ = refl

_ : (pipeTable do
       • "method | error"
       • "ours | 0.1")
  ≡ pipeTable ("method | error" ∷ "ours | 0.1" ∷ [])
_ = refl

_ : (stack "top" do
       • do heading 2 "B"; "below"
       • "last")
  ≡ stack "top" ((do heading 2 "B"; "below") ∷ "last" ∷ [])
_ = refl

_ : (bullets do md "see [here](u)") ≡ bullets (leaf (text "see " ∷ link "u" "here" ∷ []) ∷ [])
_ = refl

-- nested in layout, with no parentheses
new old : Talk
new = do
  page "Title" do
    columns do
      "left"
      column
      bullets do
        md "a target %m" θ
        "background"
    pause
    classed "callout" do
      "the goal"

old = page "Title" (do
  columns (do
    paragraph "left"
    column
    bullets (md "a target %m" θ ∷ "background" ∷ []))
  pause
  classed "callout" (paragraph "the goal"))

_ : new ≡ old
_ = refl
