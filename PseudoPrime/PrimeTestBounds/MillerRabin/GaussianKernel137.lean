/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterKernel656

/-! # Common principal kernel for K137 and K197 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The main kernel for K137 and K197 has pole parameter 11/10 and
support ending at exp(21/8). Both comparisons use the same Mellin kernel. -/
noncomputable def gaussianKernel137 : LLS.PaperStatements.MellinKernel :=
  quarterKernel656

/-- The principal contribution for the K137/K197 kernel has the same
positive coefficient as the quarter-square kernel, at any later cutoff. -/
theorem gaussian_principal_delta_137 :
    71780481 / 100000000 <
      4 * (∫ u : ℝ in (0 : ℝ)..1, (gaussianKernel137.transform u).re / Real.sqrt u) -
        (gaussianKernel137.function (1 / 2)).re := by
  exact quarter_principal_delta_656

/-- The upper side of the K137/K197 principal coefficient enclosure,
using lower Taylor bounds for both positive exponentials. -/
theorem gaussian_principal_delta_upper :
    4 * (∫ u : ℝ in (0 : ℝ)..1, (gaussianKernel137.transform u).re / Real.sqrt u) -
        (gaussianKernel137.function (1 / 2)).re ≤
      0.71780482 := by
  rw [gaussianKernel137, quarterKernel656, LLS.PaperStatements.rationalPole_half_value,
    LLS.PaperStatements.rationalPole_cutoff_moment _ _ _ _ (by norm_num only)]
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.choose,
    Nat.factorial, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  have ha := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 231 / 80) 25
  have hb := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 21 / 16) 21
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at ha hb
  have hi := one_div_le_one_div_of_le (by norm_num only) ha
  rw [one_div (Real.exp _), ← Real.exp_neg] at hi
  linarith only [hi, hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
