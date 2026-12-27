/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Complex powers after real rescaling

As in the other compatibility modules, use the upstream namespace and argument order.
The older two-real-factor lemma does not cover rescaling a point on the negative axis.
-/

/-- A nonnegative real factor splits off a complex power without changing the branch.
Handle zeros first, then use the principal logarithm of a positive rescaling. This is
used both for Mellin integrals and for zero terms with an unrestricted second factor. -/
public theorem Complex.ofReal_mul_cpow {a : ℝ} (ha : 0 ≤ a) (b r : ℂ) :
    (a * b) ^ r = (a : ℂ) ^ r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [Complex.cpow_zero, Complex.cpow_zero, Complex.cpow_zero, one_mul]
  rcases ha.eq_or_lt with h | h
  · rw [← h, Complex.ofReal_zero, zero_mul, Complex.zero_cpow hr, zero_mul]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, Complex.zero_cpow hr, mul_zero]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha' hb), Complex.log_ofReal_mul h hb,
    Complex.ofReal_log ha, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero ha', ←
    Complex.cpow_def_of_ne_zero hb]
