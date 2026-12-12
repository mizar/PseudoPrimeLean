/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevConverse

/-! # The Chebyshev psi error criterion for the Riemann hypothesis -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The Riemann hypothesis is equivalent to the existence of a positive constant `C`
and a real cutoff `X₀` such that the Chebyshev ψ error is at most `C * √x * log x ^ 2`
for every real `x ≥ X₀`. The forward direction uses the Lee–Nosal estimate, and
the reverse direction uses the Mellin criterion. -/
theorem riemannHypothesis_iff_psiError :
    RiemannHypothesis ↔
      ∃ C : ℝ,
        0 < C ∧ ∃ X₀ : ℝ, ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 :=
  ⟨fun h ↦ psi_error_of_lee_nosal (fun _ hx ↦ psi_lee_nosal_of_RH h hx),
    RiemannZeta.riemannHypothesis_of_psiError⟩

end PseudoPrime.AnalyticNumberTheory.Arithmetic
