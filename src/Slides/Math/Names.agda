{-# OPTIONS --safe --without-K #-}

-- The Greek letters as formulas: `θ`, `ψ`, `Σ` instead of `greek theta` in every deck.  Opt-in (it
-- takes names such as `π`, `σ`, `λ` that a deck may want for itself), and the LaTeX of any other
-- symbol is `raw "\\hbar"`.  There is no `λ`: it is a keyword of Agda (`greek lambda`).

module Slides.Math.Names where

open import Slides.Math using (Math; greek)
import Slides.Math as M

α β γ δ ε θ μ ν π ρ σ τ φ χ ψ ω : Math
α = greek M.alpha; β = greek M.beta; γ = greek M.gamma; δ = greek M.delta; ε = greek M.epsilon
θ = greek M.theta; μ = greek M.mu; ν = greek M.nu; π = greek M.pi
ρ = greek M.rho; σ = greek M.sigma; τ = greek M.tau; φ = greek M.phi; χ = greek M.chi
ψ = greek M.psi; ω = greek M.omega

Γ Δ Θ Λ Π Σ Φ Ψ Ω : Math
Γ = greek M.Gamma; Δ = greek M.Delta; Θ = greek M.Theta; Λ = greek M.Lambda; Π = greek M.Pi
Σ = greek M.Sigma; Φ = greek M.Phi; Ψ = greek M.Psi; Ω = greek M.Omega
