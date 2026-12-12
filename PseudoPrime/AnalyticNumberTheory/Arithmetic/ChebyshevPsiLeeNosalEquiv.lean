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

/-! # The Lee–Nosal criterion for the Riemann hypothesis -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The Lee–Nosal bound for the normalized Chebyshev ψ error on `x ≥ 101`
is equivalent to RH. In the reverse direction, discard the nonnegative
`log (log x)` term once `x ≥ exp 1` and apply the Chebyshev error criterion. -/
theorem riemannHypothesis_iff_psi_lee_nosal :
    RiemannHypothesis ↔
      ∀ x : ℝ,
        101 ≤ x →
          |Chebyshev.psi x - x| / Real.sqrt x ≤
            Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) :=
  ⟨fun h _ hx ↦ psi_lee_nosal_of_RH h hx, fun h ↦
    RiemannZeta.riemannHypothesis_of_psiError (psi_error_of_lee_nosal h)⟩

end PseudoPrime.AnalyticNumberTheory.Arithmetic
