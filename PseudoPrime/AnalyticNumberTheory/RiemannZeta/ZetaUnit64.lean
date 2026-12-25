/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGrouped64
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGrouped64
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFinite64

/-! # Normalized Euler–Maclaurin products and coefficients -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Product of k shifted factors scaled by 4N. The normalization limits
each factor to the unit disk on the endpoint domain. -/
noncomputable def emUnit (s : ℂ) (N k : ℕ) : ℂ :=
  emRatio s N k / 4 ^ k

/-- Scale the rational Bernoulli coefficient to compensate for the
additional division by four at each step of the normalized product. -/
def emScaledBern (j : ℕ) : ℚ :=
  emBern j * 4 ^ (2 * j + 1)

/-- A single update of the normalized product uses one small multiplier. -/
theorem em_unit_succ (s : ℂ) (N k : ℕ) :
    emUnit s N (k + 1) = emUnit s N k * ((s + k) / (4 * N)) := by
  rw [emUnit, emUnit, em_ratio_succ, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The two powers of four cancel term by term, so grouping after
normalization preserves the exact coefficient. -/
theorem em_scaled_eq (s : ℂ) (N : ℕ) :
    emCoefficient s N 32 =
      1 / 2 + (N : ℂ) / (s - 1) +
        ∑ j ∈ Finset.range 32, (emScaledBern j : ℂ) * emUnit s N (2 * j + 1) := by
  rw [emCoefficient]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [emScaledBern, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, emUnit, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num only : (4 : ℂ) ≠ 0))]

/-- The cutoff condition bounds all multipliers used in the correction. -/
theorem em_unit_factor {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 0 < N)
    (ht : |s.im| + 64 ≤ 4 * (N : ℝ)) {j : ℕ} (hj : j < 64) : ‖(s + j) / (4 * (N : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  exact (div_le_one (mul_pos (by norm_num only) (Nat.cast_pos.mpr hn))).mpr (em_factor_le hs ht hj)

/-- The exact normalized products stay in the unit disk. -/
theorem em_unit_le {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 0 < N) (ht : |s.im| + 64 ≤ 4 * (N : ℝ))
    {k : ℕ} (hk : k ≤ 64) : ‖emUnit s N k‖ ≤ 1 := by
  induction k with
  | zero =>
    simp only [emUnit, emRatio, Finset.range_zero, Finset.prod_empty, pow_zero, div_one, norm_one,
      le_refl]
  | succ k ih =>
    rw [em_unit_succ, norm_mul]
    exact
      (mul_le_of_le_one_right (norm_nonneg _) (em_unit_factor hs hn ht hk)).trans
        (ih (Nat.le_of_succ_le hk))

/-- A Bernoulli estimate with denominator 6.28 also holds with denominator
four. Moving this power to the numerator bounds each scaled weight. -/
private theorem em_bern_scale (j : ℕ) :
    |(bernoulli (2 * j + 2) : ℝ)| * 4 ^ (2 * j + 1) ≤ ((2 * j + 2).factorial : ℝ) := by
  have h := em_bernoulli_bound (Nat.succ_pos j) (Set.left_mem_Icc.mpr zero_le_one)
  rw [bernoulliFun_eval_zero, Nat.mul_succ] at h
  have ht := (le_div_iff₀ (pow_pos (by norm_num only : (0 : ℝ) < 6.28) _)).mp h
  have hp :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 4) (by norm_num only : (4 : ℝ) ≤ 6.28)
      (2 * j + 2)
  have hu := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ht
  rw [pow_succ (4 : ℝ) (2 * j + 1), ← mul_assoc] at hu
  linarith only [hu]

/-- The normalized rational weights have modulus at most one. -/
theorem em_scaled_bern_le (j : ℕ) : ‖(emScaledBern j : ℂ)‖ ≤ 1 := by
  have hf : (0 : ℝ) < (2 * j + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Complex.norm_ratCast, emScaledBern, emBern, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat, abs_mul, abs_div, abs_of_pos hf,
    abs_of_pos (pow_pos (by norm_num only : (0 : ℝ) < 4) _), div_mul_eq_mul_div]
  exact (div_le_one hf).mpr (em_bern_scale j)

/-- With height at least thirteen the pole contributes at most 1600/13,
and each of the 32 normalized corrections costs at most one. -/
theorem em_coefficient_le {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 0 < N) (hm : N ≤ 1600)
    (hl : 13 ≤ |s.im|) (ht : |s.im| + 64 ≤ 4 * (N : ℝ)) : ‖emCoefficient s N 32‖ ≤ 160 := by
  have h : 13 ≤ ‖s - 1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.one_im, sub_zero]
    exact hl
  have hp : ‖(N : ℂ) / (s - 1)‖ ≤ 1600 / 13 := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div₀ (by norm_num only) (by exact_mod_cast hm) (by norm_num only) h
  rw [em_scaled_eq]
  refine
    (norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hp)) (norm_sum_le _ _)).trans ?_)
  have he : ∀ j ∈ Finset.range 32, ‖(emScaledBern j : ℂ) * emUnit s N (2 * j + 1)‖ ≤ 1 := by
    intro j hj
    have hk := Finset.mem_range.mp hj
    have hu := em_unit_le hs hn ht (show 2 * j + 1 ≤ 64 by linarith only [hk])
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (em_scaled_bern_le j)
  refine (add_le_add le_rfl (Finset.sum_le_sum he)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_div, norm_one, Complex.norm_ofNat]
  norm_num only

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
