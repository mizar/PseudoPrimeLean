/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPolePrincipalError
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.FinerLLSConstants2
public import PseudoPrime.LLS.RiemannWeightedErrorBounds

/-! # Sharp logarithmic Mangoldt error for the refined kernel -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under RH and positive `x`, the logarithmically weighted Mangoldt error is bounded
by `(231/5000) sqrt x + (1839/1000) log(max 1 x) + 2`. Combine the explicit formula
with the certified Riemann zero mass and include the interval below one. -/
theorem refined_log_mangoldt_error (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    |AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x - x| ≤
      (231 / 5000 : ℝ) * Real.sqrt x + (1839 / 1000 : ℝ) * Real.log (max 1 x) + 2 := by
  by_cases hlarge : 1 < x
  · rw [max_eq_right hlarge.le]
    have hlo := LLS.riemannWeightedLower_of_RH hRH x hlarge
    have he := (abs_le.mp (LLS.abs_logWeightedMangoldtSum_error_le hRH hlarge)).2
    have ht : 0 ≤ AnalyticNumberTheory.RiemannZeta.riemannZetaLogTrivialZeroSeries x := by
      apply tsum_nonneg
      intro k
      exact
        div_nonneg (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hlarge).le) _)
          (mul_nonneg (by norm_num only) (sq_nonneg _))
    have hm :=
      mul_le_mul_of_nonneg_right AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_231_div_10000
        (add_nonneg (Real.sqrt_nonneg x) zero_le_one)
    have hl := mul_le_mul_of_nonneg_right Analysis.log_two_mul_pi_lt.le (Real.log_pos hlarge).le
    have hl0 :=
      mul_nonneg (Real.log_nonneg (by nlinarith only [Real.pi_gt_three] : 1 ≤ 2 * Real.pi))
        (Real.log_pos hlarge).le
    rw [abs_le]
    constructor <;>
      nlinarith only [hlo, he, ht, hm, hl, hl0, Real.pi_lt_four, Real.pi_pos,
        sq_nonneg (Real.pi - 4)]
  · have hsmall := le_of_not_gt hlarge
    rw [LLS.logWeightedMangoldtSum_eq_zero_of_le_one hsmall, zero_sub, abs_neg, abs_of_pos hx,
      max_eq_left hsmall, Real.log_one, mul_zero, add_zero]
    linarith only [hsmall, Real.sqrt_nonneg x]

/-- For a scale at least one and a nonnegative point in the kernel support, the
logarithmic Mangoldt error is bounded using the common support endpoint. Apply the sharp
pointwise estimate and monotonicity of the logarithm, including the zero endpoint. -/
theorem refined_scaled_mangoldt_error (hRH : RiemannHypothesis) {x u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u)
    (hub : u ≤ Real.exp (21 / 8 : ℝ)) :
    |AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) - x * u| ≤
      (231 / 5000 : ℝ) * Real.sqrt x * Real.sqrt u + (1839 / 1000 : ℝ) * (Real.log x + 21 / 8) +
        2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : (1 : ℝ) ≤ Real.exp (21 / 8 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num only)
  have hX : 1 ≤ x * Real.exp (21 / 8 : ℝ) := by
    nlinarith only [hx, hb, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb)]
  by_cases hu0 : 0 < u
  · have he := refined_log_mangoldt_error hRH (mul_pos hx0 hu0)
    have hmax : max 1 (x * u) ≤ x * Real.exp (21 / 8 : ℝ) :=
      max_le hX (mul_le_mul_of_nonneg_left hub hx0.le)
    have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left (1 : ℝ) (x * u))) hmax
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [Real.sqrt_mul hx0.le] at he
    linarith only [he, hl]
  · have heq : u = 0 := le_antisymm (le_of_not_gt hu0) hu
    rw [heq, mul_zero, LLS.logWeightedMangoldtSum_eq_zero_of_le_one (by norm_num only), sub_self,
      abs_zero, Real.sqrt_zero, mul_zero]
    linarith only [Real.log_nonneg hx]

end PseudoPrime.PrimeTestBounds.MillerRabin
