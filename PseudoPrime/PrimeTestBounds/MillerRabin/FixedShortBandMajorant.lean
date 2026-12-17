/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCoefficients
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPolynomial

/-! # Uniform tail bounds for the centered cosine series -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem power_bound {z : ℕ → ℤ} (hz : ∀ i < 800, |z (800 + i)| ≤ 10 ^ 9) (k : ℕ) :
    |(bandPower z k 800 : ℝ)| ≤ 800 * (10 ^ 9 * 800 ^ k) := by
  rw [band_power_cast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ _i ∈ Finset.range 800, (10 : ℝ) ^ 9 * 800 ^ k) = 800 * (10 ^ 9 * 800 ^ k) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  apply le_trans _ he.le
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  have hu : (i : ℝ) + 1 ≤ 800 := by exact_mod_cast Nat.succ_le_of_lt h
  have hl : (i : ℝ) ^ k ≤ (i + 1) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact
    mul_le_mul (by exact_mod_cast hz i h)
      ((sub_le_self _ (pow_nonneg (Nat.cast_nonneg _) _)).trans
        (pow_le_pow_left₀ (by positivity) hu k))
      (sub_nonneg.mpr hl) (by norm_num only)

private theorem coeff_bound {z : ℕ → ℤ} (hz : ∀ i < 800, |z (800 + i)| ≤ 10 ^ 9) (j : ℕ) :
    |bandCoeffs z j| ≤ 16 * 8 ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) := by
  dsimp only [bandCoeffs, bandCoefficient]
  push_cast
  generalize 2 * j + 1 = k
  rw [abs_div, abs_div, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos zero_lt_two, abs_of_pos (by positivity : (0 : ℝ) < 100 ^ k)]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial k)),
    abs_of_pos (by norm_num only : (0 : ℝ) < 10 ^ 11)]
  have hf : 0 < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_right_comm _ _ ((10 : ℝ) ^ 11), div_le_div_iff_of_pos_right hf,
    div_le_iff₀ (by norm_num only), div_le_iff₀ (by positivity)]
  have h := power_bound hz k
  rw [show (800 : ℝ) = 8 * 100 by norm_num only, mul_pow] at h
  linarith only [h]

private theorem factorial_step {k : ℕ} (hk : 73 ≤ k) :
    16 * 8 ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) ≤
      16 * 8 ^ k / (Nat.factorial k : ℝ) * (1 / 2) := by
  have h : (73 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (128 : ℝ) ≤ ((k : ℝ) + 1 + 1) * (k + 1) :=
    le_trans (by norm_num only : (128 : ℝ) ≤ 75 * 74)
      (mul_le_mul (by linarith only [h]) (by linarith only [h]) (by norm_num only) (by positivity))
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_add]
  push_cast
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm
      (show (0 : ℝ) ≤ 8 ^ k * (Nat.factorial k : ℝ) by positivity)]

/-- After 36 terms the normalized cosine coefficients are bounded
by 10^(-38) times a geometric sequence, uniformly on both low rows. -/
theorem band_coeff_tail {z : ℕ → ℤ} (hz : ∀ i < 800, |z (800 + i)| ≤ 10 ^ 9) :
    BandTail (bandCoeffs z) 36 (1 / 10 ^ 38) := by
  refine ⟨by positivity, fun j ↦ (coeff_bound hz _).trans ?_⟩
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    norm_num only [Nat.factorial]
  | succ j
    ih =>
    rw [show 2 * (j + 1 + 36) + 1 = 2 * (j + 36) + 1 + 2 by ring, pow_succ (1 / 2 : ℝ), ← mul_assoc]
    have hk : 73 ≤ 2 * (j + 36) + 1 := by linarith only [Nat.zero_le j]
    exact (factorial_step hk).trans (mul_le_mul_of_nonneg_right ih (by norm_num only))

end PseudoPrime.PrimeTestBounds.MillerRabin
