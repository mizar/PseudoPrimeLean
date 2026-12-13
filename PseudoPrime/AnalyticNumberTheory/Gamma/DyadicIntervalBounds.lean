/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaDyadicIntervalBounds
public import PseudoPrime.AnalyticNumberTheory.Gamma.RefinedScale

/-! # Interval bounds for the actual ramified dyadic series -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- At prime two, combine the actual finite ramified Euler loss with the
full signed ramp series on a scale interval. The Euler cost remains its
exact signed expression and the ramp becomes a finite exponential sum.
This is the quantity whose rational interval certificates must establish
the three-quarters dyadic budget. -/
theorem gamma_dyadic_ramified_actual_cost_le_interval (K : Finset ℕ) {x lo hi : ℝ} (hlo : 0 < lo)
    (hlox : lo ≤ x) (hxhi : x ≤ hi) :
    (∑ k ∈ K, gammaResolventMangoldtWeight (2 ^ (k + 1))) +
        Real.log 2 *
          ((∑' k : ℕ, Analysis.exponentialRampLocalCorrection 0 ((2 : ℝ) ^ (k + 1) / x) (k + 1)) /
            Real.sqrt x) ≤
      Real.log 2 * gammaPrimeEulerCost 2 +
        Real.log 2 *
          ((∑ k ∈ Finset.range ⌊Real.log ((99 / 40 : ℝ) * hi) / Real.log 2⌋₊,
              Real.exp (-((2 : ℝ) ^ (k + 1) / hi))) /
            Real.sqrt lo) := by
  exact
    add_le_add (sum_gammaMangoldt_primePowers_le_cost Nat.prime_two K)
      (mul_le_mul_of_nonneg_left
        (Analysis.gamma_ramified_series_le_interval_exp_prefix (by norm_num only) hlo hlox hxhi)
        (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)))

end PseudoPrime.AnalyticNumberTheory.Gamma
