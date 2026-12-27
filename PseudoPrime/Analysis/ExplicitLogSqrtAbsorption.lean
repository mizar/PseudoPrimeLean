/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit cutoffs for logarithmic and square-root remainders

These estimates turn certified analytic error coefficients into explicit decimal
modulus thresholds. They do not supply the analytic error coefficients themselves.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For positive `L`, its logarithm is bounded by its square root. Apply the logarithm
 tangent inequality at `sqrt L / 2` and `log 2 ≤ 1`. This bounds logarithmic remainders
 without an unspecified asymptotic cutoff. -/
theorem log_le_sqrt_of_pos {L : ℝ} (hL : 0 < L) : Real.log L ≤ Real.sqrt L := by
  have hs := Real.sqrt_pos.mpr hL
  have ht := Real.log_le_sub_one_of_pos (div_pos hs (show (0 : ℝ) < 2 by norm_num only))
  rw [Real.log_div hs.ne' (show (2 : ℝ) ≠ 0 by norm_num only)] at ht
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num only)
  have he := Real.log_sqrt hL.le
  nlinarith only [ht, h2, he]

/-- The natural logarithm of ten is at least two. Compare ten with nine and use
 the certified lower bound for `log 3`. This converts decimal powers to log scales. -/
theorem two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  have hm :=
    Real.log_le_log (show (0 : ℝ) < 9 by norm_num only) (show (9 : ℝ) ≤ 10 by norm_num only)
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num only, Real.log_pow] at hm
  norm_num only at hm
  linarith only [hm, Real.log_three_gt_d9]

end PseudoPrime.Analysis
