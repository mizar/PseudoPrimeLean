/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.Analysis.RoundedEulerProduct

/-! # Uniform rational bounds for rounded logarithm certificates -/

public section

namespace PseudoPrime.Analysis

/-- At a nonnegative displacement of at most one half, the rational Taylor remainder
is at most the corresponding power of one half. This bounds the certificate width
without evaluating the series at each input. -/
theorem rational_log_remainder_le_half_pow {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) (m : ℕ) :
    rationalLogRemainder x m ≤ (1 / 2 : ℚ) ^ m := by
  rw [rationalLogRemainder, abs_of_nonneg hx₀]
  apply (div_le_iff₀ (by linarith only [hx₁])).mpr
  calc
    x ^ (m + 1) ≤ (1 / 2 : ℚ) ^ (m + 1) := pow_le_pow_left₀ hx₀ hx₁ _
    _ = (1 / 2 : ℚ) ^ m * (1 / 2) := pow_succ _ _
    _ ≤ (1 / 2 : ℚ) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx₁]) (pow_nonneg (by norm_num only) _)

/-- The rational logarithm series is nonnegative for a nonnegative displacement.
Termwise nonnegativity bounds the upper Taylor endpoint. -/
theorem rational_log_series_nonneg {x : ℚ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ rationalLogSeries x m :=
  Finset.sum_nonneg fun i _ ↦
    div_nonneg (pow_nonneg hx _) (add_nonneg (Nat.cast_nonneg i) zero_le_one)

/-- Dividing a positive natural number by the next binary power puts the reduced
displacement in the closed interval from zero to one half. The two inequalities
come from the defining binary bounds for the natural logarithm base two. -/
theorem binary_log_displacement {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 : ℚ) - n / 2 ^ (n.log2 + 1) ∧
      (1 : ℚ) - n / 2 ^ (n.log2 + 1) ≤ 1 / 2 := by
  have hlo : 2 ^ n.log2 ≤ n := (Nat.le_log2 (Nat.ne_of_gt hn)).mp le_rfl
  have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hloQ : (2 : ℚ) ^ n.log2 ≤ n := by exact_mod_cast hlo
  have hhiQ : (n : ℚ) < (2 : ℚ) ^ (n.log2 + 1) := by exact_mod_cast hhi
  have hpow : (0 : ℚ) < 2 ^ (n.log2 + 1) := pow_pos (by norm_num only) _
  constructor
  · have h := (div_lt_iff₀ hpow).mpr (by rwa [one_mul] : (n : ℚ) < 1 * 2 ^ (n.log2 + 1))
    exact sub_nonneg.mpr h.le
  · have h : (1 / 2 : ℚ) ≤ n / 2 ^ (n.log2 + 1) :=
      (le_div_iff₀ hpow).mpr (calc
        (1 / 2 : ℚ) * 2 ^ (n.log2 + 1) = 2 ^ n.log2 := by
          rw [pow_succ]
          ring
        _ ≤ n := hloQ)
    linarith only [h]

/-- Rounding downward to a positive grid does not increase the value.
Use the floor inequality before dividing by the positive grid. -/
theorem rational_grid_floor_le {G : ℕ} (hG : 0 < G) (q : ℚ) :
    rationalGridFloor G q ≤ q := by
  have hGq : (0 : ℚ) < G := Nat.cast_pos.mpr hG
  rw [rationalGridFloor, div_le_iff₀ hGq]
  exact Int.floor_le _

/-- Rounding a nonnegative value downward to a natural grid stays nonnegative.
The numerator is a nonnegative integer floor. -/
theorem rational_grid_floor_nonneg {G : ℕ} {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ rationalGridFloor G q := by
  rw [rationalGridFloor]
  have h : 0 ≤ ⌊q * (G : ℚ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hq (Nat.cast_nonneg _))
  exact div_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- A Taylor interval of width at most `ε` lies within `ε` of its rounded upper endpoint
when the positive grid has spacing at most `ε`. Rounding is downward by at most one tick. -/
theorem rounded_log_enclosure {G : ℕ} (hG : 0 < G) {lo hi ε : ℚ}
    (hwidth : hi - lo ≤ ε) (hgrid : 1 / (G : ℚ) ≤ ε) :
    rationalGridFloor G hi - ε ≤ lo ∧ hi ≤ rationalGridFloor G hi + ε := by
  have hdown := rational_grid_floor_le hG hi
  have herr := (abs_le.mp (rationalGridFloor_error hG hi)).2.trans hgrid
  exact ⟨by linarith only [hwidth, hdown], by linarith only [herr]⟩

end PseudoPrime.Analysis
