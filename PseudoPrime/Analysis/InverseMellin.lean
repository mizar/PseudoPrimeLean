/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.MellinInversion

/-! # Inverse Mellin integration on a vertical line -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Inverse Mellin integral of `K` on the vertical line of real part `c`.
The parameterization `s = c + it` cancels the `i` in `ds/(2πi)`.
For an admissible kernel it agrees on all the allowed vertical lines. -/
noncomputable def inverseMellin (K : ℂ → ℂ) (c u : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    MeasureTheory.integral MeasureTheory.volume
      (fun t : ℝ ↦ K ((c : ℂ) + Complex.I * t) * (u : ℂ) ^ (-((c : ℂ) + Complex.I * t)))

/-- On the imaginary axis the Mellin phase has norm one at each positive scale.
The integral of the kernel norm therefore bounds the inverse transform uniformly. -/
theorem norm_inverseMellin_zero_le (K : ℂ → ℂ) {u : ℝ} (hu : 0 < u) :
    ‖inverseMellin K 0 u‖ ≤ (1 / (2 * Real.pi)) *
      ∫ t : ℝ, ‖K (Complex.I * t)‖ := by
  have hp : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (mul_pos (by norm_num only) Real.pi_pos)
  unfold inverseMellin
  simp only [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  convert MeasureTheory.norm_integral_le_integral_norm _ using 1
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, neg_zero, Real.rpow_zero, mul_one]

end PseudoPrime.Analysis
