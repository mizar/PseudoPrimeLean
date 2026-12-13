/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.RefinedLogWeightedBounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogTrivialSupport
public import PseudoPrime.LLS.RiemannWeightedBounds
public import PseudoPrime.Analysis.LogarithmicRatios
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMassBounds

/-! # Part 1 reciprocal saving and the general RH lower bound -/

@[expose] public section

namespace PseudoPrime.LLS

/-- The refined reciprocal saving A*(q), with constant 32873/20800.
It is nonnegative and supplies the saving in the improved Part 1 comparison. -/
noncomputable def refinedAuxiliaryTerm (q : ℕ) : ℝ :=
  max 0
    (2 * Real.log (Real.log q) - 32873 / 20800 -
      AnalyticNumberTheory.Arithmetic.primeFactorLogSum q)

/-- Under RH and prime triviality up to x>1, the original-level logarithmic sum
is bounded below by the Riemann main term minus its zero-mass error and the common-factor cost.
Use the exact arbitrary-cutoff support identity and the uniform common-factor estimate.
This estimate applies at arbitrary cutoffs without any character GRH assumption. -/
theorem characterLogSum_re_ge_of_prime_trivial_RH {q : ℕ} [NeZero q] (x : ℝ)
    (χ : DirichletCharacter ℂ q) (hx : 1 < x) (hRH : RiemannHypothesis)
    (htrivial : ∀ p : ℕ, p.Prime → ¬p ∣ q → (p : ℝ) ≤ x → χ p = 1) :
    x - Real.log (2 * Real.pi) * Real.log x - 1 -
        2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass * (Real.sqrt x + 1) -
        (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 ≤
      (AnalyticNumberTheory.Arithmetic.characterLogWeightedSum x χ).re := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hr := riemannWeightedLower_of_RH hRH x hx
  have hc := AnalyticNumberTheory.Arithmetic.commonFactorLogWeightedSum_le (NeZero.ne q) hx0
  rw [AnalyticNumberTheory.Arithmetic.characterLogSum_re_eq_sub_of_prime_trivial x χ hx0 htrivial]
  linarith only [hr, hc]

end PseudoPrime.LLS
