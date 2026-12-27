/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MellinTent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit pointwise envelopes for the tent kernel -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At real part b > 0 the complex segment multiplier depends
continuously on t. Its denominator never vanishes. -/
theorem continuous_mellinSegment {b : ℝ} (hb : 0 < b) (u : ℝ) : Continuous (mellinSegment b u) := by
  have hc : Continuous (fun t => Complex.exp (linePoint b t * u)) :=
    Complex.continuous_exp.comp ((continuous_linePoint b).mul continuous_const)
  exact (hc.sub continuous_const).div (continuous_linePoint b) (linePoint_ne hb)

/-- The tent kernel is continuous at every real ordinate when b > 0,
being a product of continuous segment multipliers. -/
theorem continuous_mellinTentKernel {b : ℝ} (hb : 0 < b) (h u : ℝ) :
    Continuous (mellinTentKernel b h u) := by
  exact
    (continuous_const.mul ((continuous_mellinSegment hb h).pow 2)).mul
      (continuous_mellinSegment hb u)

/-- The modulus of the vertical coordinate is at least its absolute
height. This is the comparison for reciprocal decay. -/
theorem abs_le_norm_linePoint (b t : ℝ) : |t| ≤ ‖linePoint b t‖ := by
  have he : (linePoint b t).im = t := by
    rw [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  exact (congrArg abs he.symm).le.trans (Complex.abs_im_le_norm _)

/-- For any real u the segment numerator is bounded in norm
by exp(bu)+1. Allow any upper bound R for the reciprocal modulus
of the line coordinate to cover central and outer regions alike. -/
theorem norm_segment_le {b t R : ℝ} (hR : ‖linePoint b t‖⁻¹ ≤ R) (u : ℝ) :
    ‖mellinSegment b u t‖ ≤ (Real.exp (b * u) + 1) * R := by
  rw [mellinSegment, norm_div, div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg _))).trans ?_
  rw [norm_line_exp, norm_one]
  exact mul_le_mul_of_nonneg_left hR (add_nonneg (Real.exp_pos _).le zero_le_one)

/-- Integrating the exponential gives an envelope h exp(bh) for
the segment of length h ≥ 0 on the vertical line b > 0. It is
uniform in t, including t = 0. -/
theorem norm_segment_short {b h : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (t : ℝ) :
    ‖mellinSegment b h t‖ ≤ h * Real.exp (b * h) := by
  have he : mellinSegment b h t = ∫ y : ℝ in 0..h, Complex.exp (linePoint b t * y) := by
    rw [integral_exp_mul_complex (linePoint_ne hb t), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mellinSegment]
  rw [he, mul_comm h]
  refine
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (b * h)) ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hh])
  intro y hy
  rw [Set.uIoc_of_le hh] at hy
  rw [norm_line_exp, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hy.2 hb.le

/-- At positive height modulus the same segment gains the extra
factor U/|t| when hU ≥ 2, by bounding the numerator at both ends. -/
theorem norm_segment_outer {b h U t : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hw : 2 ≤ h * U) (ht : 0 < |t|) :
    ‖mellinSegment b h t‖ ≤ h * Real.exp (b * h) * (U * |t|⁻¹) := by
  have he := Real.one_le_exp (mul_nonneg hb.le hh)
  refine (norm_segment_le (inv_anti₀ ht (abs_le_norm_linePoint b t)) h).trans ?_
  rw [← mul_assoc, mul_right_comm h]
  exact
    mul_le_mul_of_nonneg_right
      (by linarith only [he, mul_le_mul_of_nonneg_right hw (Real.exp_pos (b * h)).le])
      (inv_nonneg.mpr ht.le)

/-- Common amplitude of the kernel bounds. The two short segments
supply exp(bh)², and the segment of length u supplies exp(bu)+1.
It includes the Fourier factor but leaves h² outside. -/
noncomputable def tentAmplitude (b h u : ℝ) : ℝ :=
  1 / (2 * Real.pi) * Real.exp (b * h) ^ 2 * (Real.exp (b * u) + 1)

/-- Every real choice of the three parameters gives a nonnegative
amplitude, as required to integrate the pointwise bounds. -/
theorem tentAmplitude_nonneg (b h u : ℝ) : 0 ≤ tentAmplitude b h u := by
  exact
    mul_nonneg
      (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two Real.pi_pos.le)) (sq_nonneg _))
      (add_nonneg (Real.exp_pos _).le zero_le_one)

/-- Combine a normalized bound D on the short segment and R on
the reciprocal line coordinate. This separates the three uses
of the segment bound from their common complex norm calculation. -/
private theorem tent_re_le {b h u t D R : ℝ} (hd : ‖mellinSegment b h t‖ ≤ h * Real.exp (b * h) * D)
    (hr : ‖linePoint b t‖⁻¹ ≤ R) :
    |(mellinTentKernel b h u t).re| ≤ tentAmplitude b h u * h ^ 2 * R * D ^ 2 := by
  have hp := div_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one) (mul_nonneg zero_le_two Real.pi_pos.le)
  have hu := norm_segment_le hr u
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [mellinTentKernel, mellinTent, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp,
    norm_pow]
  refine
    (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hp) hu
          (mul_nonneg hp (sq_nonneg _)) ((norm_nonneg _).trans hu)).trans_eq
      ?_
  rw [tentAmplitude]
  ring

/-- At b ≥ 1/2, bound the real kernel at any height by twice
the amplitude times h². Use the real part of the denominator. -/
theorem tent_re_central {b h : ℝ} (hb : 1 / 2 ≤ b) (hh : 0 ≤ h) (u t : ℝ) :
    |(mellinTentKernel b h u t).re| ≤ tentAmplitude b h u * h ^ 2 * 2 := by
  have h0 : 0 < b := by linarith only [hb]
  have hl := Complex.re_le_norm (linePoint b t)
  rw [linePoint_re] at hl
  have hr : ‖linePoint b t‖⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (h0.trans_le hl)).mpr (by linarith only [hb, hl])
  have hd := (norm_segment_short h0 hh t).trans_eq (mul_one _).symm
  exact (tent_re_le (u := u) hd hr).trans_eq (by rw [one_pow, mul_one])

/-- Away from height zero the real kernel is bounded by the
amplitude times h²/|t|. This gives the logarithmic middle range. -/
theorem tent_re_middle {b h t : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (ht : 0 < |t|) (u : ℝ) :
    |(mellinTentKernel b h u t).re| ≤ tentAmplitude b h u * h ^ 2 * |t|⁻¹ := by
  have hd := (norm_segment_short hb hh t).trans_eq (mul_one _).symm
  exact
    (tent_re_le (u := u) hd (inv_anti₀ ht (abs_le_norm_linePoint b t))).trans_eq
      (by rw [one_pow, mul_one])

/-- For hU ≥ 2 the real kernel gains (U/|t|)² at nonzero height,
providing cubic decay on the tails beyond U. -/
theorem tent_re_outer {b h t U : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hw : 2 ≤ h * U) (ht : 0 < |t|)
    (u : ℝ) :
    |(mellinTentKernel b h u t).re| ≤ tentAmplitude b h u * h ^ 2 * |t|⁻¹ * (U * |t|⁻¹) ^ 2 := by
  exact tent_re_le (norm_segment_outer hb hh hw ht) (inv_anti₀ ht (abs_le_norm_linePoint b t))

end PseudoPrime.Analysis
