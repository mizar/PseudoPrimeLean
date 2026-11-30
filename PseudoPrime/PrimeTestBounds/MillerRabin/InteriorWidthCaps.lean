/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds

/-! # Rational principal coefficients for the narrow triangular kernels -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm bounds on the positive ratios turn into upper bounds on the
two principal coefficients. The term `exp (-9)` is bounded by `1 / 8100`. -/
private theorem width_caps {a A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : a ≤ Real.log (A / 4))
    (hb : a / 2 ≤ Real.log (B / (156 + 832 / 8100))) (h₉ : Real.log 8100 ≤ 9) :
    4 * Real.exp a ≤ A ∧ 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B := by
  have hd : (0 : ℝ) < 156 + 832 / 8100 := by norm_num only
  have hA' := (Real.le_log_iff_exp_le (div_pos hA (by norm_num only))).mp ha
  have hB' := (Real.le_log_iff_exp_le (div_pos hB hd)).mp hb
  have he : Real.exp (-9) ≤ 1 / 8100 := by
    have h := (Real.log_le_iff_le_exp (by norm_num only : (0 : ℝ) < 8100)).mp h₉
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num only : (0 : ℝ) < 8100) h
  refine ⟨by linarith only [hA'], ?_⟩
  rw [sub_eq_add_neg, Real.exp_add]
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (a / 2))
  have h := (le_div_iff₀ hd).mp hB'
  linarith only [hm, h]

/-- The common logarithm bound ensures that `8100` lies below `exp 9`. -/
private theorem log8100_le : Real.log 8100 ≤ 9 := by
  simpa only [Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 8100) (j := 13) (n := 40) (lo := 8) (hi := 9)
        (by decide +kernel)).2

/-- Certified square-root and fourth-root principal coefficients at width five. -/
public theorem interior_width5_caps :
    4 * Real.exp 5 ≤ 594 ∧ 156 * Real.exp (5 / 2) + 832 * Real.exp (5 / 2 - 9) ≤ 1902 := by
  apply width_caps (by norm_num only) (by norm_num only) ?_ ?_ log8100_le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 594 / 4) (j := 7) (n := 40) (lo := 5) (hi := 6)
          (by decide +kernel)).1
  · simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 1902 / (156 + 832 / 8100)) (j := 4) (n := 40)
          (lo := 5 / 2) (hi := 3) (by decide +kernel)).1

/-- Certified principal coefficients at width `21/4`. -/
public theorem interior_width525_caps :
    4 * Real.exp (21 / 4) ≤ 763 ∧
      156 * Real.exp (21 / 4 / 2) + 832 * Real.exp (21 / 4 / 2 - 9) ≤ 2155 := by
  apply width_caps (by norm_num only) (by norm_num only) ?_ ?_ log8100_le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 763 / 4) (j := 8) (n := 40) (lo := 21 / 4)
          (hi := 6) (by decide +kernel)).1
  · simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 2155 / (156 + 832 / 8100)) (j := 4) (n := 40)
          (lo := 21 / 4 / 2) (hi := 3) (by decide +kernel)).1

/-- Certified principal coefficients at width `11/2`. -/
public theorem interior_width55_caps :
    4 * Real.exp (11 / 2) ≤ 979 ∧
      156 * Real.exp (11 / 2 / 2) + 832 * Real.exp (11 / 2 / 2 - 9) ≤ 2442 := by
  apply width_caps (by norm_num only) (by norm_num only) ?_ ?_ log8100_le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 979 / 4) (j := 8) (n := 40) (lo := 11 / 2)
          (hi := 6) (by decide +kernel)).1
  · simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 2442 / (156 + 832 / 8100)) (j := 4) (n := 40)
          (lo := 11 / 2 / 2) (hi := 3) (by decide +kernel)).1

/-- Positive caps follow from the logarithmic inequalities for the two principal-cost
coefficients, using the shared bound on the exponential correction at minus nine. -/
public theorem interior_width_caps_of_logs {a A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : a ≤ Real.log (A / 4)) (hb : a / 2 ≤ Real.log (B / (156 + 832 / 8100))) :
    4 * Real.exp a ≤ A ∧ 156 * Real.exp (a / 2) + 832 * Real.exp (a / 2 - 9) ≤ B :=
  width_caps hA hB ha hb log8100_le

end PseudoPrime.PrimeTestBounds.MillerRabin
