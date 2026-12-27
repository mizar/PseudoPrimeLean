/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayTransfer
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevLogSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict order and triple logarithm criteria for a single fixed line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A strict order improvement over sqrt(x) log² x on all sufficiently
large real x holds exactly when the right root divided by log² x has
vanishing leading coefficient. Apply the general transfer to the square
scale at coefficient zero. This theorem assumes no cancellation. -/
theorem psi_log_square_iff_ray :
    (∀ ε : ℝ,
        0 < ε →
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ ε * Real.sqrt x * Real.log x ^ 2) ↔
      ∀ ε : ℝ,
        0 < ε → ∃ s : ℝ, Real.exp 60 ≤ s ∧ ∀ x ≥ s, psiRayPositive x ≤ ε * Real.log x ^ 2 := by
  exact psi_leading_iff_ray psiScale_square.grows 0

/-- Saving a factor log log x over the square scale is equivalent
to the corresponding bound for the right root throughout a real
ray. Transfer the proved growth of L²/log L without assuming RH. -/
theorem psi_log_saving_iff_ray :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * (Real.log x ^ 2 / Real.log (Real.log x))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp 60 ≤ s ∧
              ∀ x ≥ s, psiRayPositive x ≤ C * (Real.log x ^ 2 / Real.log (Real.log x)) := by
  exact psi_growth_iff_ray psiScale_log_saving.grows

/-- The triple logarithm square estimate on a real ray is equivalent
to the same bound for a single right root of the fixed covariance.
Use the divergence of the scale and the unconditional transfer.
Neither bound is asserted separately. -/
theorem psi_triple_iff_ray :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log (Real.log (Real.log x)) ^ 2) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp 60 ≤ s ∧
              ∀ x ≥ s, psiRayPositive x ≤ C * Real.log (Real.log (Real.log x)) ^ 2 := by
  exact psi_growth_iff_ray psiScale_triple.grows

/-- Multiplying the triple logarithm square by sqrt(1+log(1+v))
at v = log log log x gives the relaxed scale. The all-real estimate
is equivalent to a bound for the same right root at this scale.
Apply the unconditional transfer to the established growth result. -/
theorem psi_slow_iff_ray :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * psiSlowRate (Real.log (Real.log (Real.log x)))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp 60 ≤ s ∧
              ∀ x ≥ s, psiRayPositive x ≤ C * psiSlowRate (Real.log (Real.log (Real.log x))) := by
  exact psi_growth_iff_ray psiScale_slow.grows

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
