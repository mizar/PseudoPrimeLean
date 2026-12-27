/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # Reciprocal two-pole kernels and adjustable Poisson widths -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The rational function 1/((s+a)(s+b)) for two real pole distances.
It is totalized at the poles. This is the function used in adjustable compact
Mellin profiles and their pointwise resolvent majorants. -/
noncomputable def twoPoleFunction (a b : ℝ) (s : ℂ) : ℂ :=
  1 / ((s + a) * (s + b))

/-- The two-pole function with distances 1/2 and 1/2+h.
Positive gap h makes the second pole strictly left of the first.
This replaces the fixed gap one in finite-scale kernel design. -/
noncomputable def reciprocalGapFunction (h : ℝ) (s : ℂ) : ℂ :=
  twoPoleFunction (1 / 2) (1 / 2 + h) s

/-- If c>0 and c^2<=a*b, the two-pole norm on the imaginary axis is bounded
by 1/(c^2+t^2). Compare the real part of a conjugate product with its norm.
This avoids a special-purpose polynomial calculation for each pole pair. -/
theorem twoPoleFunction_norm_le_resolvent {a b c t : ℝ} (hc : 0 < c) (hab : c ^ 2 ≤ a * b) :
    ‖twoPoleFunction a b (Complex.I * t)‖ ≤ 1 / (c ^ 2 + t ^ 2) := by
  have he : ((Complex.I * (t : ℂ) + a) * star (Complex.I * t + b)).re = a * b + t ^ 2 := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, mul_zero, zero_add, sub_zero]
    ring
  have hd := Complex.re_le_norm ((Complex.I * (t : ℂ) + a) * star (Complex.I * t + b))
  rw [he, norm_mul, norm_star] at hd
  have hp : 0 < c ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg t)
  have hbound : c ^ 2 + t ^ 2 ≤ ‖Complex.I * (t : ℂ) + a‖ * ‖Complex.I * (t : ℂ) + b‖ := by
    linarith only [hd, hab]
  rw [twoPoleFunction, norm_div, norm_one, norm_mul]
  exact one_div_le_one_div_of_le hp hbound

end PseudoPrime.Analysis
