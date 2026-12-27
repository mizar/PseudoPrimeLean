/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.TriangularPrincipalUpperBounds

/-! # Principal comparison for triangular kernels -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- At a positive scale and nonzero index, the principal summand is the von Mangoldt
weight times the triangular profile. The transform formula gives the identity for any
positive width; it is used to compare principal sums of different widths. -/
private theorem term {a x : ℝ} (ha : 0 < a) (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    ((triangularMellinKernel ha).summand (1 : DirichletCharacter ℂ 1) x n).re =
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * triangularKernelProfile a (n / x) := by
  have hp : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
  simp only [MellinKernel.summand, ite_eq_right hn,
    MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)), mul_one, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [triangular_transform_of_function _ ha rfl hp]

/-- At positive input, the width-`a` profile is bounded by the width-18 profile
shifted by `2 * (18 - a)`, for `a ≤ 18`. The triangle inequality controls the shift. -/
theorem profile_le_shift {a u : ℝ} (ha : a ≤ 18) (hu : 0 < u) :
    triangularKernelProfile a u ≤ triangularKernelProfile 18 (Real.exp (2 * (18 - a)) * u) := by
  unfold triangularKernelProfile
  rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  apply max_le_max_left
  have h := abs_add_le (2 * (18 - a)) (Real.log u)
  rw [abs_of_nonneg (mul_nonneg (by norm_num only) (sub_nonneg.mpr ha))] at h
  linarith only [h]

/-- Compare the principal sums at width `0 < a ≤ 18` and width 18.
At positive scale `x`, the shifted scale absorbs the profile translation. -/
theorem triangular_principal_le_shift {a x : ℝ} (ha : 0 < a) (hcap : a ≤ 18) (hx : 0 < x) :
    (∑' n : ℕ, (triangularMellinKernel ha).summand (1 : DirichletCharacter ℂ 1) x n).re ≤
      (∑' n : ℕ,
          (triangularMellinKernel (by norm_num only : (0 : ℝ) < 18)).summand
            (1 : DirichletCharacter ℂ 1) (Real.exp (-(2 * (18 - a))) * x) n).re := by
  have hy : 0 < Real.exp (-(2 * (18 - a))) * x := mul_pos (Real.exp_pos _) hx
  have haSum :=
    Complex.hasSum_re
      (MellinKernel.summable_summand (triangularMellinKernel ha) (1 : DirichletCharacter ℂ 1)
          hx).hasSum
  have h18 :=
    Complex.hasSum_re
      (MellinKernel.summable_summand (triangularMellinKernel (by norm_num only : (0 : ℝ) < 18))
          (1 : DirichletCharacter ℂ 1) hy).hasSum
  rw [← haSum.tsum_eq, ← h18.tsum_eq]
  apply Summable.tsum_le_tsum
  · intro n
    by_cases hn : n = 0
    · subst n
      simp only [MellinKernel.summand, ite_true, Complex.zero_re, le_refl]
    · rw [term ha hx hn, term (by norm_num only) hy hn]
      apply mul_le_mul_of_nonneg_left
      · have hu : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
        have h := profile_le_shift hcap hu
        have he :
          (n : ℝ) / (Real.exp (-(2 * (18 - a))) * x) = Real.exp (2 * (18 - a)) * ((n : ℝ) / x) := by
          rw [Real.exp_neg, inv_mul_eq_div, div_div_eq_mul_div, ← mul_div_assoc, mul_comm (n : ℝ)]
        rw [he]
        exact h
      · exact div_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (Real.sqrt_nonneg _)
  · exact haSum.summable
  · exact h18.summable

/-- At positive scale, the width-eight principal sum is at most the width-eighteen
principal sum at scale `exp (-20) * x`. Compare nonnegative summands and sum the
pointwise profile bound; this is the first step toward the middle-range principal budget. -/
theorem triangular8_principal_le_shift {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ,
          (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
            (1 : DirichletCharacter ℂ 1) x n).re ≤
      (∑' n : ℕ,
          (triangularMellinKernel (by norm_num only : (0 : ℝ) < 18)).summand
            (1 : DirichletCharacter ℂ 1) (Real.exp (-20) * x) n).re := by
  simpa only [show -(2 * (18 - (8 : ℝ))) = -20 by norm_num only] using
    triangular_principal_le_shift (by norm_num only : (0 : ℝ) < 8) (by norm_num only) hx

/-- Under RH and at positive scale, bound the width-eight principal sum by the
existing width-eighteen arithmetic estimate at the shifted scale. This transfers the
available principal budget to the narrow kernel needed for the middle range. -/
theorem triangular8_principal_upper (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ,
          (triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)).summand
            (1 : DirichletCharacter ℂ 1) x n).re ≤
      300000000 * Real.sqrt (Real.exp (-20) * x) +
        1300000 * (Real.exp (-20) * x) ^ (1 / 4 : ℝ) := by
  exact
    (triangular8_principal_le_shift hx).trans
      (triangular18_level_one_arithmetic_upper_of_rh hRH (mul_pos (Real.exp_pos _) hx))

end PseudoPrime.LLS.PaperStatements
