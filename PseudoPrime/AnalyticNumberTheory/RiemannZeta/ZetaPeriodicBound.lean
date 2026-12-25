/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaPeriodicStep
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaPeriodicStep
import Mathlib.Analysis.Real.Pi.Bounds

/-! # An explicit bound for an even periodic Bernoulli tail -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The cosine series of every positive even order is dominated term
by term by the reciprocal squares, including the zero term at n = 0. -/
private theorem em_cos_le (x : ℝ) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ‖1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * x)‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))]
  have he : 2 ≤ 2 * r := Nat.le_mul_of_pos_right _ hr
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, zero_pow (by exact (lt_of_lt_of_le (by decide) he).ne'),
      zero_pow (by decide : 2 ≠ 0), div_zero, zero_mul]
  have hu : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  refine
    (mul_le_of_le_one_right (one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) _))
          (Real.abs_cos_le_one _)).trans
      ?_
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hu) _) (pow_le_pow_right₀ hu he)

/-- A uniform bound on even Bernoulli polynomials. Fourier summation
and the reciprocal-square series give the constant four. Replacing
twice pi by 6.28 leaves a rational majorant for all later checks. -/
theorem em_bernoulli_bound {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * r) x| ≤ 4 * ((2 * r).factorial : ℝ) / 6.28 ^ (2 * r) := by
  have h :=
    (hasSum_one_div_nat_pow_mul_cos hr.ne' hx).norm_le_of_bounded hasSum_zeta_two (em_cos_le x hr)
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have ht := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    linarith only [ht]
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hf : (0 : ℝ) < (2 * r).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := h.trans hpi
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (pow_pos hp _), abs_of_pos two_pos, abs_of_pos hf] at hb
  change (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r).factorial : ℝ) * |bernoulliFun (2 * r) x| ≤ 2 at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hf, div_mul_eq_mul_div, div_le_iff₀ two_pos] at hb
  rw [le_div_iff₀ (pow_pos (by norm_num only : (0 : ℝ) < 6.28) _), mul_comm]
  have hu :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 6.28)
      (show (6.28 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_d2]) (2 * r)
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (by linarith only [hb])

/-- The majorant for the periodic integral at order 64 has exponent
-129/2. The polynomial was bounded on the full closed unit interval. -/
private theorem em_integral_le {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 0 < N) :
    ‖emPeriodic s N 64‖ ≤
      ∫ x in Set.Ioi (N : ℝ), (4 * (Nat.factorial 64 : ℝ) / 6.28 ^ 64) * x ^ (-(129 / 2 : ℝ)) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hd :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num only : -(129 / 2 : ℝ) < -1) hp).const_mul
      (4 * (Nat.factorial 64 : ℝ) / 6.28 ^ 64)
  unfold emPeriodic
  apply (MeasureTheory.norm_integral_le_integral_norm _).trans
  apply MeasureTheory.integral_mono_of_nonneg
  · filter_upwards with x using norm_nonneg _
  · exact hd
  · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 := hp.trans hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.neg_re, Complex.natCast_re, hs, Nat.cast_ofNat,
      show -(1 / 2 : ℝ) - 64 = -(129 / 2) by norm_num only, mul_comm]
    exact
      mul_le_mul_of_nonneg_right
        (em_bernoulli_bound (r := 32) (by decide) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
        (Real.rpow_nonneg hx0.le _)

/-- Multiplication by the integer power N^64 leaves only a square root
in the integrated majorant, independently of the complex parameter. -/
private theorem em_integral_scale {u : ℝ} (hu : 0 < u) :
    u ^ 64 * (∫ x in Set.Ioi u, x ^ (-(129 / 2 : ℝ))) = Real.sqrt u / (127 / 2) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num only) hu,
    show -(129 / 2 : ℝ) + 1 = -(127 / 2) by norm_num only, div_neg, neg_div, neg_neg, ←
    mul_div_assoc, ← Real.rpow_ofNat, ← Real.rpow_add hu,
    show (64 : ℝ) + -(127 / 2) = 1 / 2 by norm_num only, Real.sqrt_eq_rpow]

/-- For the cutoffs used in the endpoint checks, sqrt N is at most 40.
Scaling before the comparison cancels the power in the rising product. -/
theorem em_periodic_64_scaled {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 0 < N) (hu : N ≤ 1600) :
    (N : ℝ) ^ 64 * ‖emPeriodic s N 64‖ ≤
      4 * (Nat.factorial 64 : ℝ) / 6.28 ^ 64 * (40 / (127 / 2)) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have hq : Real.sqrt (N : ℝ) ≤ 40 := by
    rw [Real.sqrt_le_iff]
    exact
      ⟨by norm_num only, by
        norm_num only; exact_mod_cast hu⟩
  refine (mul_le_mul_of_nonneg_left (em_integral_le hs hn) (pow_nonneg hp.le 64)).trans ?_
  rw [MeasureTheory.integral_const_mul, mul_left_comm, em_integral_scale hp]
  have hf : (0 : ℝ) < Nat.factorial 64 := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (by norm_num only))
      (div_nonneg (mul_nonneg (by norm_num only) hf.le) (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
