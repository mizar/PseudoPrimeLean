/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.TriangleModulus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Fourier transform of the triangular weight -/

public section

namespace PseudoPrime.Analysis

/-- Characteristic function of the density 2(1-v) on the unit interval.
Its modulus is the damping factor for the triangular zero sum. -/
@[expose]
noncomputable def triangleTransform (y : ℝ) : ℂ :=
  ∫ v in (0 : ℝ)..1, 2 * (1 - (v : ℂ)) * Complex.exp (v * ((y : ℂ) * Complex.I))

/-- The Fourier integrand is continuous, including at zero frequency. -/
theorem triangle_transform_continuous (y : ℝ) :
    Continuous (fun v : ℝ ↦ 2 * (1 - (v : ℂ)) * Complex.exp (v * ((y : ℂ) * Complex.I))) :=
  (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

/-- Multiplying by the squared frequency removes the apparent singularity.
The product rule cancels the constant terms in the primitive. -/
private theorem weighted_exp_integral (z : ℂ) :
    -(z ^ 2) * (∫ v in (0 : ℝ)..1, 2 * (1 - (v : ℂ)) * Complex.exp (v * z)) =
      2 * (1 + z - Complex.exp z) := by
  let F := fun v : ℝ ↦ -2 * ((1 - (v : ℂ)) * z + 1) * Complex.exp (v * z)
  have hd (v : ℝ) : HasDerivAt F (-(z ^ 2) * (2 * (1 - (v : ℂ)) * Complex.exp (v * z))) v := by
    have hv := (hasDerivAt_id' v).ofReal_comp
    have hl := (((hv.const_sub 1).mul_const z).add_const 1).const_mul (-2)
    convert hl.mul (hv.mul_const z).cexp using 1
    simp only [Complex.ofReal_one, one_mul]
    ring
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - (v : ℂ)) * Complex.exp (v * z)) :=
    (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
      ((continuous_const.mul hc).intervalIntegrable _ _)]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul, Complex.exp_zero]
  ring

/-- The transform at zero equals the total mass of the triangle. -/
theorem triangle_transform_zero : triangleTransform 0 = 1 := by
  have hd (v : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 * (u : ℂ) - (u : ℂ) ^ 2) (2 * (1 - (v : ℂ))) v := by
    have hv := (hasDerivAt_id' v).ofReal_comp
    convert (hv.const_mul 2).sub (hv.pow 2) using 1
    norm_num only [Nat.cast_ofNat, Complex.ofReal_one]
    ring
  simp only [triangleTransform, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
      ((continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).intervalIntegrable _
        _)]
  norm_num only [Complex.ofReal_one, Complex.ofReal_zero]

/-- The squared frequency times the transform has the real part
2(1-cos y) and the imaginary part 2(y-sin y). -/
theorem triangle_transform_scaled (y : ℝ) :
    (y : ℂ) ^ 2 * triangleTransform y =
      2 * (1 + (y : ℂ) * Complex.I - Complex.exp (y * Complex.I)) := by
  have he := weighted_exp_integral ((y : ℂ) * Complex.I)
  rw [mul_pow, Complex.I_sq, mul_neg_one, neg_neg] at he
  exact he

/-- The sign of the frequency changes neither squared component. -/
private theorem fourier_energy_abs (y : ℝ) :
    (|y| - Real.sin |y|) ^ 2 + (1 - Real.cos |y|) ^ 2 =
      (y - Real.sin y) ^ 2 + (1 - Real.cos y) ^ 2 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sin_neg, Real.cos_neg]
    ring

/-- The Fourier integral has precisely the triangular modulus at the
absolute frequency, for both forward and backward averages. -/
theorem triangle_transform_norm (y : ℝ) : ‖triangleTransform y‖ = triangleModulus |y| := by
  by_cases h : y = 0
  · rw [h, triangle_transform_zero, norm_one, abs_zero, triangleModulus_zero]
  have hp := abs_pos.mpr h
  have he := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (triangle_transform_scaled y)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.sq_norm] at he
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (triangleModulus_pos hp).le).mp
  rw [triangleModulus_sq hp, fourier_energy_abs, eq_div_iff (pow_ne_zero 4 hp.ne')]
  linarith only [he]

end PseudoPrime.Analysis
