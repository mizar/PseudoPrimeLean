/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMediumBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The fixed high cutoff and its smoothed sieve allowance -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The high cutoff is exp(2L/7 - 10) rounded down for the finite
Selberg weights. The unrounded exponential bounds excluded bases. -/
@[expose]
noncomputable def highCutoff (L : ℝ) : ℕ :=
  ⌊Real.exp (2 / 7 * L - 10)⌋₊

/-- The high sieve uses the improved denominator 2/7 - 9.5/L,
which is at least one quarter from log height 280 onwards. -/
theorem high_eta_lower {L : ℝ} (hl : 280 ≤ L) : 1 / 4 ≤ 2 / 7 + -9.5 / L := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hl] : 0 < L)]
  linarith only [hl]

/-- The truncated normalizer is at least L/4, even after rounding
the fixed exponential cutoff to an integer. -/
theorem high_normalizer_lower {L : ℝ} (hl : 280 ≤ L) : L / 4 ≤ windowSelberg (highCutoff L) := by
  apply le_trans _ (high_selberg_lower hl)
  rw [div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right (high_eta_lower hl) (by linarith only [hl])

/-- Cubing the exponential comparison bounds the fixed parameter
exp(-35/3) with only the lower bound for exp(1). -/
theorem high_fixed_decay : Real.exp (-(35 / 3)) ≤ 0.0000086 := by
  have h : (2.718 : ℝ) ^ 35 ≤ Real.exp 1 ^ 35 :=
    pow_le_pow_left₀ (by norm_num only) (by linarith only [Real.exp_one_gt_d9]) _
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  apply
    le_of_pow_le_pow_left₀ (n := 3) (by decide) (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
  rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, show (3 : ℝ) * (35 / 3) = 35 by ring]
  linarith only [h]

/-- A tangent at 280 bounds log L by 0.0203 L on the high range.
The initial value follows by cubing and comparing with exp(17). -/
theorem high_log_upper {L : ℝ} (hl : 280 ≤ L) : Real.log L ≤ 0.0203 * L := by
  have hp : 0 < L := by linarith only [hl]
  have h :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.718)
      (by linarith only [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ Real.exp 1) 17
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
  have he : Real.log ((280 : ℝ) ^ 3) ≤ 17 := by
    rw [Real.log_le_iff_le_exp (by norm_num only)]
    linarith only [h]
  rw [Real.log_pow, Nat.cast_ofNat] at he
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 280))
  rw [Real.log_div hp.ne' (by norm_num only)] at ht
  linarith only [hl, he, ht]

/-- At the fixed high cutoff the first and second powers of the
decay factor bound the normalized numerator of the block estimate. -/
theorem high_block_decay :
    25000 * Real.exp (-(35 / 3)) + 1400 * Real.exp (-(35 / 3)) ^ 2 ≤ 0.215001 := by
  linarith only [high_fixed_decay, pow_le_pow_left₀ (Real.exp_pos _).le high_fixed_decay 2]

/-- The total nonconstant contribution after multiplying the block
bound by the dyadic frequency cost is at most 0.369 times sqrt x / L.
Only the quarter-height lower bound for J is needed. -/
theorem high_frequency_cost {L S J : ℝ} (hl : 280 ≤ L) (hs : 0 ≤ S) (hj : L / 4 ≤ J) :
    5.25 * Real.log L *
        ((25000 * Real.exp (-(35 / 3)) + 1400 * Real.exp (-(35 / 3)) ^ 2) * S / J ^ 2) ≤
      0.369 * S / L := by
  have hp : 0 < L := by linarith only [hl]
  have hq : 0 < L / 4 := div_pos hp (by norm_num only)
  have ht :=
    mul_le_mul (high_log_upper hl) high_block_decay
      (add_nonneg (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num only) (sq_nonneg _)))
      (mul_nonneg (by norm_num only) hp.le)
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (hq.trans_le hj)) hp]
  have hu := mul_le_mul_of_nonneg_right ht (mul_nonneg hs hp.le)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hj 2) hs
  linarith only [hu, hv, mul_nonneg (sq_nonneg L) hs]

/-- The combined allowance for all nonzero frequencies before
multiplication by the endpoint logarithm. Here S is the central
square root and J is the truncated normalizer. -/
@[expose]
noncomputable def highOscillation (L S J : ℝ) : ℝ :=
  5.25 * Real.log L * ((25000 * Real.exp (-(35 / 3)) + 1400 * Real.exp (-(35 / 3)) ^ 2) * S / J ^ 2)

/-- Expanding both endpoints by 0.003 S costs at most 0.024 S/L.
With the nonconstant part, this gives the 0.393 survivor allowance. -/
theorem high_survivor_budget {L S J h : ℝ} (hl : 280 ≤ L) (hs : 0 ≤ S) (hj : L / 4 ≤ J) :
    (h + 2 * (0.003 * S)) / J + highOscillation L S J ≤ h / J + 0.393 * S / L := by
  have hp : 0 < L := by linarith only [hl]
  have he :=
    div_le_div_of_nonneg_left
      (mul_nonneg zero_le_two (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 0.003) hs))
      (div_pos hp (by norm_num only : (0 : ℝ) < 4)) hj
  have hf := high_frequency_cost hl hs hj
  rw [add_div, add_assoc]
  apply add_le_add le_rfl
  apply (add_le_add he hf).trans
  rw [div_div_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only) hp.le

/-- Excluded prime bases cost at most 0.001 S/L in the count.
The difference of the cutoff and central exponents absorbs a
constant exponential and a linear lower bound for the remainder. -/
theorem high_cutoff_cost {L : ℝ} (hl : 280 ≤ L) :
    (highCutoff L : ℝ) ≤ 0.001 * Real.exp (L / 2) / L := by
  have h : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
    pow_le_pow_left₀ (by norm_num only) (by linarith only [Real.exp_one_gt_d9]) _
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h
  have ha : L ≤ 0.001 * Real.exp (10 + 3 / 14 * L) := by
    rw [Real.exp_add]
    have hp : 0 ≤ 1 + 3 / 14 * L := by linarith only [hl]
    have ht :=
      mul_le_mul h (Real.add_one_le_exp (3 / 14 * L)) (by linarith only [hp]) (Real.exp_pos _).le
    linarith only [ht, hl]
  apply (Nat.floor_le (Real.exp_pos _).le).trans
  rw [le_div_iff₀ (by linarith only [hl] : 0 < L)]
  apply (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans
  rw [mul_left_comm, ← Real.exp_add, show 2 / 7 * L - 10 + (10 + 3 / 14 * L) = L / 2 by ring]

/-- After adding excluded bases, the high count including the
smoothed extension costs at most 0.394 S/L beyond the main term. -/
theorem high_total_budget {L h : ℝ} (hl : 280 ≤ L) (hh : 0 ≤ h) :
    let J := windowSelberg (highCutoff L)
    let S := Real.exp (L / 2)
    (h + 2 * (0.003 * S)) / J + highOscillation L S J + highCutoff L ≤
      h / ((2 / 7 + -9.5 / L) * L) + 0.394 * S / L := by
  intro J S
  have hp : 0 < L := by linarith only [hl]
  have he : 0 < 2 / 7 + -9.5 / L := by linarith only [high_eta_lower hl]
  have hm := div_le_div_of_nonneg_left hh (mul_pos he hp) (high_selberg_lower hl)
  apply
    (add_le_add (high_survivor_budget hl (Real.exp_pos _).le (high_normalizer_lower hl))
        (high_cutoff_cost hl)).trans
  rw [add_assoc, ← add_div, ← add_mul]
  exact
    add_le_add hm
      (by
        norm_num only; exact le_rfl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
