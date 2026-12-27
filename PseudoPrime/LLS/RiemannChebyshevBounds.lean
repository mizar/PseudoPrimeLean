/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences
public import PseudoPrime.LLS.RiemannWeightedUpperBounds
public import PseudoPrime.LLS.RiemannWeightedBounds

/-! # RH bounds for Chebyshev sums used in truncated kernel estimates

The logarithmic zeta explicit formula has square-root error. Elementary finite
differences give short-interval Chebyshev bounds. Choosing a three-quarter-power
step yields a quantitative error for the unsmoothed sum without an external PNT.
-/

@[expose] public section

namespace PseudoPrime.LLS

/-- Under RH and x > 1, bound the difference of the logarithmically weighted
Mangoldt sum and x by explicit logarithmic and square-root terms. Combine the
proved upper and lower logarithmic zeta bounds; all omitted terms are nonnegative.
This is the two-sided input for recovering unsmoothed Mangoldt partial sums. -/
theorem logWeightedMangoldtSum_error_le_log_sqrt (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    |AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x - x| ≤
      Real.log (2 * Real.pi) * Real.log x + 1 +
        2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass * (Real.sqrt x + 1) +
        Real.sqrt x / 20 := by
  have hlo := riemannWeightedLower_of_RH hRH x hx
  have hhi := logWeightedMangoldtSum_le_add_sqrt_twentieth hRH hx
  have hl :=
    mul_nonneg (Real.log_nonneg (by nlinarith only [Real.pi_gt_three] : 1 ≤ 2 * Real.pi))
      (Real.log_pos hx).le
  have hm : 0 ≤ AnalyticNumberTheory.RiemannXi.riemannZeroMass := abs_nonneg _
  have hs := mul_nonneg hm (add_nonneg (Real.sqrt_nonneg x) zero_le_one)
  rw [abs_le]
  constructor <;> nlinarith only [hlo, hhi, hl, hs, Real.sqrt_nonneg x]

end PseudoPrime.LLS
