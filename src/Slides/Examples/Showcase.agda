{-# OPTIONS --safe --without-K #-}

-- Every DSL feature once (pause, fragments, math, references, tables, stacks, placed boxes,
-- diagrams, animations, scripts), for the golden and browser tests.  Build with `make showcase`.

module Slides.Examples.Showcase where

open import Data.Product using (_,_)

open import Slides.Prelude
import Slides.Math as M
open import Slides.Deck.Raw using (script; mount)
open import Slides.Math.Names using (π)
open import Slides.Diagram.Style using (filled; stroked)
import Slides.Diagram.Syntax as D
open import Slides.Deck.Anim using (Anim; frame′; txtL; _⨾_)
open import Slides.Diagram.Geometry using (east; west)

resources : Resources
resources = record
  { references =
      ("Knuth84" , "D. Knuth. The TeXbook. Addison-Wesley, 1984.")
    ∷ ("Moggi91" , "E. Moggi. Notions of computation and monads. 1991.")
    ∷ []
  }

open Checked resources

-- ∑ᵢ₌₀ⁿ i = n (n + 1) / 2
gauss : M.Math
gauss = M.sum (M.var "i" M.≡ 0) "n" "i" M.≡ M.frac ("n" M.* M.paren ("n" M.+ 1)) 2

-- e^{iπ} + 1 = 0
euler : M.Math
euler = (M.var "e" M.^ ("i" M.* π)) M.+ 1 M.≡ 0

box′ : String → Dia ℕ
box′ s = framed 110 50 defaultStyle (D.text (λ n → n) 100 16 s defaultStyle)

pipeline : Dia ℕ
pipeline = connect "parse" east "render" west defaultStyle
  (beside (named "parse" (box′ "parse")) (beside (spacer 70 0) (named "render" (framed 110 50 (fill "#355") (D.text (λ n → n) 100 16 "render" defaultStyle)))))

twoCircles : Dia ℕ
twoCircles = beside (disc 20 (stroke "#e55")) (disc 20 (stroke "#5e5"))

word : String → Anim
word w = frame′ 1 (txtL 40 w defaultStyle)

showcase : Talk
showcase = do
  titleSlide "Showcase" "every feature of the DSL" "A. Speaker"

  slide (do heading 2 "Pause"
            paragraph "visible from the start"
            pause
            paragraph "appears on the first step"
            bullets ("and" ∷ "so" ∷ "do" ∷ "these" ∷ [])
            columns (do
              paragraph "left column"
              column
              paragraph "right column")
            notes "Speaker notes stay out of the fragments.")

  slide (do heading 2 "Explicit fragments"
            incremental ("one" ∷ "two" ∷ "three" ∷ [])
            fragmentWith "fade-up" (paragraph "and a styled one"))

  slide (do heading 2 "Typed math"
            displayMath gauss
            displayMath euler
            paragraph (md "inline: %m and %m" (M.frac "a" "b") (M.sqrt 2)))

  slide (do heading 2 "Marked-up text"
            paragraph ("plain, " ⊕ emph "emphasis" ⊕ ", " ⊕ strong "strong" ⊕ ", " ⊕ codeSpan "code"
                       ⊕ " and a " ⊕ link "https://reveal.js" "link"))

  slide (do heading 2 "Checked resources"
            figure "plot.svg" "A declared figure"
            figureWidth "plot.svg" 40 "The same figure at 40% of the width"
            paragraph ("Citations: " ⊕ cite "Moggi91" ⊕ " and " ⊕ cite "Knuth84"))

  slide (do heading 2 "A table"
            table ("feature" ∷ "status" ∷ [])
              (("pause" ∷ "done" ∷ []) ∷ ("math" ∷ "done" ∷ []) ∷ []))

  background "#1b3a4b" ⊳ slide (do heading 2 "A background"
                                   box "Box" (paragraph "boxes hold content"))

  transition "zoom" ⊳ stack (do heading 2 "Vertical A"; paragraph "press down")
        ( (do heading 2 "Vertical B"; code "agda" "id : {A : Set} → A → A\nid x = x")
        ∷ [] )

  slide (do heading 2 "References"
            bibliography)

  slide (do heading 2 "Placed boxes"
            placed 10 50 30 20 (paragraph "a box at 10%, 50%")
            pause
            placed 60 50 30 20 (paragraph "appears on the first step"))

  slide (do heading 2 "A diagram"
            diagram "pipeline" 70 pipeline
            pause
            diagram "result" 40 twoCircles)

  slide (do heading 2 "Animations"
            animateActs "steps" 40 100 ((word "one" ⨾ word "two") ∷ word "three" ∷ [])
            animateLoop "blink" 20 200 (word "tick" ⨾ word "tock"))

  slide (do heading 2 "Scripting"
            paragraph "The next line is written by JavaScript."
            mount "scripted"
            script "document.getElementById('scripted').textContent = 'script ran: ' + slide.querySelectorAll('h2').length + ' heading';")
