/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.EulerMascheroniBounds
public import PseudoPrime.Analysis.LogarithmicMainTerms

/-! # Retained even reciprocal error at small analytic scales -/

@[expose] public section

namespace PseudoPrime.LLS

/-- For y>=1, retain the exact even reciprocal error at the square radius.
The nonnegative factor 1-y^(-2) permits the Euler constant lower bound.
This supplies the low-radius endpoint comparison without a uniform error relaxation. -/
theorem evenReciprocalError_le_exact {y : ℝ} (hy : 1 ≤ y) :
    Analysis.primitiveReciprocalEvenMainError (y ^ 2) ≤
      -(1961 / 2000 : ℝ) + (2 * Real.log y + 103 / 80) / y ^ 2 := by
  have hypos : 0 < y := by linarith only [hy]
  have hxpos : 0 < y ^ 2 := sq_pos_of_pos hypos
  have hfactor : 0 ≤ 1 - 1 / y ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_one hxpos).mpr
    nlinarith only [hy]
  have hgammaLower : (23 / 80 : ℝ) ≤ Real.eulerMascheroniConstant / 2 := by
    linarith only [Analysis.twentyThree_fortieths_lt_eulerMascheroniConstant]
  have hgamma := mul_le_mul_of_nonneg_right hgammaLower hfactor
  have hlog2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  unfold Analysis.primitiveReciprocalEvenMainError
  rw [Real.log_pow]
  have hneg := neg_le_neg hgamma
  calc
    -Real.log 2 - Real.eulerMascheroniConstant / 2 * (1 - 1 / y ^ 2) +
          (2 * Real.log y + 1) / y ^ 2 ≤
        -(693 / 1000 : ℝ) - (23 / 80 * (1 - 1 / y ^ 2)) + (2 * Real.log y + 1) / y ^ 2 :=
      by nlinarith only [hlog2, hneg]
    _ = -(1961 / 2000 : ℝ) + (2 * Real.log y + 103 / 80) / y ^ 2 := by ring

/-- For `y ≥ 8`, the exact even reciprocal main error at `y^2` is bounded by
`-1961/2000 + (2 log y + 103/80)/y^2`. The proof keeps the factor
`1 - y⁻²` attached to the lower bound for `γ/2` before collecting terms. -/
theorem reciprocalEvenError_le_exactEnvelope {y : ℝ} (hy : 8 ≤ y) :
    Analysis.primitiveReciprocalEvenMainError (y ^ 2) ≤
      -(1961 / 2000 : ℝ) + (2 * Real.log y + 103 / 80) / y ^ 2 := by
  exact evenReciprocalError_le_exact (by linarith only [hy])

end PseudoPrime.LLS
