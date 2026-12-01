/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Uniform norm bound for the Miller–Rabin dual Fourier multiplier -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem dual_sq_le (u : ℝ) :
    let b := Real.log (201 / 100)
    4 * ((4 / 3 : ℝ) ^ 2 + (67 / 100) ^ 2 - 2 * (4 / 3) * (67 / 100) * Real.cos (b * u)) /
      (1 + u ^ 2) ≤ (199 / 150 : ℝ) ^ 2 := by
  let b := Real.log (201 / 100)
  have hb : b < 7 / 10 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num only)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 7 / 10) 5
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial] at h
    linarith only [h]
  have hbn : 0 ≤ b := Real.log_nonneg (by norm_num only)
  have hs := pow_le_pow_left₀ hbn hb.le 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := b * u)
  rw [mul_pow] at hc
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg u)
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg u))).2
  nlinarith only [hc, hm, sq_nonneg u]

private theorem dual_norm_sq (u : ℝ) :
    let b := Real.log (201 / 100)
    ‖2 * ((4 / 3 : ℂ) - (67 / 100) * Complex.exp (-((b * u : ℝ) : ℂ) * Complex.I)) /
      (1 - (u : ℂ) * Complex.I)‖ ^ 2 =
    4 * ((4 / 3 : ℝ) ^ 2 + (67 / 100) ^ 2 - 2 * (4 / 3) * (67 / 100) * Real.cos (b * u)) /
      (1 + u ^ 2) := by
  dsimp only
  rw [Complex.sq_norm, Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.div_re, Complex.div_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, mul_zero, mul_one, zero_sub, sub_zero, add_zero, neg_zero,
    Real.exp_zero, one_mul, Real.cos_neg, Real.sin_neg]
  norm_num only [Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  congr 1 <;> nlinarith only [Real.sin_sq_add_cos_sq (Real.log (201 / 100) * u)]

/-- The explicit dual Fourier multiplier has norm at most `199 / 150`
at every real frequency, by the quadratic lower estimate for cosine. -/
public theorem dual_multiplier_norm_le (u : ℝ) :
    let b := Real.log (201 / 100)
    ‖2 * ((4 / 3 : ℂ) - (67 / 100) * Complex.exp (-((b * u : ℝ) : ℂ) * Complex.I)) /
      (1 - (u : ℂ) * Complex.I)‖ ≤ 199 / 150 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num only)).mp
  rw [dual_norm_sq]
  exact dual_sq_le u

end PseudoPrime.PrimeTestBounds.MillerRabin
