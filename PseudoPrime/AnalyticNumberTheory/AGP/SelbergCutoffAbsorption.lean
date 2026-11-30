/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Exponential absorption at the Selberg cutoff -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The exponential at three exceeds twenty, by cubing the certified lower bound at one. -/
theorem twenty_lt_exp_three : (20 : ℝ) < Real.exp 3 := by
  have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num only) (by decide : 3 ≠ 0)
  rw [← Real.exp_natCast_mul] at h
  norm_num only [Nat.cast_ofNat, mul_one] at h
  linarith only [h]

/-- Exponential decay past twelve is bounded by the reciprocal of `20^4`. -/
theorem selberg_exp_neg_le {x : ℝ} (hx : 12 ≤ x) : Real.exp (-x) ≤ 1 / 160000 := by
  have h := pow_lt_pow_left₀ twenty_lt_exp_three (by norm_num only) (by decide : 4 ≠ 0)
  rw [← Real.exp_natCast_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  have hlarge := h.le.trans (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num only) hlarge

/-- Above logarithmic scale 24, the quartic factor in the squared sieve error
is absorbed by the exponential decay. Compare its affine base with an exponential
in the excess above 24. -/
theorem selberg_error_absorb {L : ℝ} (hL : 24 ≤ L) :
    192 * Real.exp (-L / 2) * (1 + 3 * L / 8) ^ 4 ≤ L / 2 := by
  let x := L - 24
  have hx : 0 ≤ x := sub_nonneg.mpr hL
  have hb : 1 + 3 * L / 8 ≤ 10 * Real.exp (3 * x / 80) := by
    have h := Real.add_one_le_exp (3 * x / 80)
    dsimp only [x] at h
    linarith only [h]
  have hp := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ 1 + 3 * L / 8) hb 4
  rw [mul_pow, ← Real.exp_natCast_mul] at hp
  have he : Real.exp (-L / 2) * Real.exp ((4 : ℕ) * (3 * x / 80)) ≤ Real.exp (-12) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [x] at hx ⊢
    norm_num only [Nat.cast_ofNat]
    linarith only [hx]
  have hi := selberg_exp_neg_le (by norm_num only : (12 : ℝ) ≤ 12)
  have hm := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-L / 2))
  calc
    _ ≤ 192 * 10 ^ 4 * Real.exp (-12) := by nlinarith only [hm, he]
    _ ≤ L / 2 := by linarith only [hi, hL]

/-- The small-prime contribution is at most one quarter of the normalized main term.
Absorb the logarithmic factor by bounding it by an exponential in the excess scale. -/
theorem selberg_small_absorb {L : ℝ} (hL : 24 ≤ L) : 2 * L * Real.exp (-(3 * L / 4)) ≤ 1 / 4 := by
  have hb : L ≤ 24 * Real.exp ((L - 24) / 24) := by
    have h := Real.add_one_le_exp ((L - 24) / 24)
    linarith only [h]
  have he : Real.exp ((L - 24) / 24) * Real.exp (-(3 * L / 4)) ≤ Real.exp (-18) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hL])
  have hm := mul_le_mul_of_nonneg_right hb (Real.exp_nonneg (-(3 * L / 4)))
  linarith only [hm, he, selberg_exp_neg_le (by norm_num only : (12 : ℝ) ≤ 18)]

/-- Beyond eighteen, the exponential tail is bounded by `20⁻⁶`.
Raise the certified lower bound at three to the sixth power. -/
private theorem exp_neg_le_one_div_twenty_pow_six {x : ℝ} (hx : 18 ≤ x) :
    Real.exp (-x) ≤ 1 / 20 ^ 6 := by
  have h := pow_lt_pow_left₀ twenty_lt_exp_three (by norm_num only) (by decide : 6 ≠ 0)
  rw [← Real.exp_natCast_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [Real.exp_neg, inv_eq_one_div]
  norm_num only [show (20 : ℝ) ^ 6 = 64000000 by norm_num only]
  exact one_div_le_one_div_of_le (by norm_num only) (h.le.trans (Real.exp_le_exp.mpr hx))

/-- At the three-eighths cutoff, the affine quartic times the exponential
decay is small enough to reserve `1/64` of the normalized main term. -/
theorem selberg_three_eighths_error {L : ℝ} (hL : 220 / 3 ≤ L) :
    64 / 3 * Real.exp (-L / 4) * (1 + 9 * L / 16) ^ 4 ≤ L / 64 := by
  let v := L - 220 / 3
  have hv := sub_nonneg.mpr hL
  have hb : 1 + 9 * L / 16 ≤ (169 / 4) * Real.exp ((9 / 676) * v) := by
    have h := Real.add_one_le_exp ((9 / 676) * v)
    dsimp only [v] at h
    linarith only [h]
  have hp := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ 1 + 9 * L / 16) hb 4
  rw [mul_pow, ← Real.exp_natCast_mul] at hp
  have he : Real.exp (-L / 4) * Real.exp ((4 : ℕ) * ((9 / 676) * v)) ≤ Real.exp (-(55 / 3)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [v]
    norm_num only [Nat.cast_ofNat]
    linarith only [hL]
  have hm := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-L / 4))
  calc
    _ ≤ 64 / 3 * (169 / 4) ^ 4 * Real.exp (-(55 / 3)) := by nlinarith only [hm, he]
    _ ≤ _ := by
      have h := exp_neg_le_one_div_twenty_pow_six (x := 55 / 3) (by norm_num only)
      linarith only [h, hL]

/-- At the three-eighths cutoff, even twice the cutoff count contributes
at most `1/24` of the normalized progression main term. -/
theorem selberg_three_eighths_small {L : ℝ} (hL : 220 / 3 ≤ L) :
    2 * L * Real.exp (-(5 * L / 8)) ≤ 1 / 24 := by
  have hb : L ≤ (220 / 3) * Real.exp ((L - 220 / 3) / (220 / 3)) := by
    have h := Real.add_one_le_exp ((L - 220 / 3) / (220 / 3))
    linarith only [h]
  have he :
    Real.exp ((L - 220 / 3) / (220 / 3)) * Real.exp (-(5 * L / 8)) ≤ Real.exp (-(275 / 6)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hL])
  have hm := mul_le_mul_of_nonneg_right hb (Real.exp_nonneg (-(5 * L / 8)))
  have h := exp_neg_le_one_div_twenty_pow_six (x := 275 / 6) (by norm_num only)
  linarith only [hm, he, h]

end PseudoPrime.AnalyticNumberTheory.AGP
