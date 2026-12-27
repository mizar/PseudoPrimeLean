/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseFormula
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroCountCap
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit positive zero counts in the upper half of a band -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A height T>0 with log T≥20 exceeds 20000. Apply the rational
lower bound for e to the tenth power, so the linear errors in the
zero count can be absorbed at a fixed rational cost. -/
theorem phase_height_lower {T : ℝ} (ht : 0 < T) (hu : 20 ≤ Real.log T) : 20000 ≤ T := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num only) he 10
  rw [← Real.exp_natCast_mul] at hp
  norm_num only [Nat.cast_ofNat, mul_one] at hp
  have h : 20000 ≤ Real.exp 10 := le_trans (by norm_num only) hp
  have hm := Real.exp_le_exp.mpr (show 10 ≤ Real.log T by linarith only [hu])
  exact h.trans (hm.trans_eq (Real.exp_log ht))

/-- Bounding log π by 1.2 suffices for a rational lower bound on the
upper half of the zero count. Apply the tangent bound to π/3 and use
the known upper bounds for π and log 3. -/
private theorem phase_log_pi_le : Real.log Real.pi ≤ 6 / 5 := by
  have h := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos (by norm_num only : (0 : ℝ) < 3))
  rw [Real.log_div Real.pi_pos.ne' (by norm_num only)] at h
  linarith only [h, Real.pi_lt_d6, Real.log_three_lt_d9]

/-- For 0<t≤T with T≥1, RH bounds the absolute count remainder
after multiplication by π. Replace the two-sided count by twice the
positive count to permit subtraction at two different heights. -/
private theorem positive_count_error (hRH : RiemannHypothesis) {t T : ℝ} (ht : 0 < t) (hy : 1 ≤ T)
    (hm : t ≤ T) :
    |2 * positiveZeroCount t * Real.pi - t * (Real.log t - Real.log (2 * Real.pi) - 1)| ≤
      (100 + 10 * Real.log T) * Real.pi := by
  have h := mul_le_mul_of_nonneg_right (count_remainder_bound hRH ht hy hm) Real.pi_pos.le
  have hπ : ∀ a b : ℝ, 1 / Real.pi * a * b * Real.pi = a * b := by
    intro a b
    rw [mul_right_comm, mul_right_comm (1 / Real.pi) a, div_mul_cancel₀ _ Real.pi_pos.ne', one_mul]
  rw [countRemainder, max_eq_left ht.le, zeroCount_eq_two_positive hRH ht.le, ←
    abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos, sub_mul, hπ] at h
  exact h

/-- For T positive with log T≥20, the main-term difference minus
the two count remainders is at least 0.07 T log T after normalizing.
Bound the logarithm and π, absorbing both additive errors via T≥20000. -/
private theorem phase_band_budget {T : ℝ} (ht : 0 < T) (hu : 20 ≤ Real.log T) :
    7 / 100 * (T * Real.log T) * (2 * Real.pi) ≤
      T / 2 * (Real.log T - Real.log Real.pi - 1) - 2 * ((100 + 10 * Real.log T) * Real.pi) := by
  have h₁ := mul_le_mul_of_nonneg_left phase_log_pi_le ht.le
  have h₂ := mul_le_mul_of_nonneg_left hu ht.le
  have h₃ :=
    mul_le_mul_of_nonneg_right (phase_height_lower ht hu)
      (Real.log_nonneg (show 1 ≤ T by linarith only [phase_height_lower ht hu]))
  have h₄ :=
    mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (show 0 ≤ T * Real.log T by linarith only [h₂, ht])
  have h₅ :=
    mul_le_mul_of_nonneg_left Real.pi_lt_d6.le
      (show 0 ≤ 100 + 10 * Real.log T by linarith only [hu])
  linarith only [h₁, h₂, h₃, h₄, h₅, hu]

/-- Given RH and log T≥20 at a positive height, at least 7T log T/100
positive zeros lie in (T/2,T] with multiplicity. Subtract the two
count estimates before rounding the logarithms, so log 2 cancels. -/
theorem positiveZeroCount_band (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) :
    7 / 100 * (T * Real.log T) ≤ positiveZeroCount T - positiveZeroCount (T / 2) := by
  have hy : 1 ≤ T := by linarith only [phase_height_lower ht hu]
  have h₁ := (abs_le.mp (positive_count_error hRH ht hy (le_refl T))).1
  have h₂ := (abs_le.mp (positive_count_error hRH (half_pos ht) hy (half_le_self ht.le))).2
  rw [Real.log_mul (by norm_num only) Real.pi_pos.ne'] at h₁ h₂
  rw [Real.log_div ht.ne' (by norm_num only)] at h₂
  apply le_of_mul_le_mul_right _ (mul_pos zero_lt_two Real.pi_pos)
  linarith only [h₁, h₂, phase_band_budget ht hu]

/-- For T positive with log T≥20, RH bounds the number of distinct
positive zeros by T log T/6. Use the multiplicity count and 2π≥6.
This limits the symmetric power dimension without assuming simplicity. -/
theorem positiveZeros_card_six (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) : ((positiveZeros T).card : ℝ) ≤ T * Real.log T / 6 := by
  have hl : 10 ≤ Real.log T := by linarith only [hu]
  have hb := (positiveZeros_card_le_count hRH ht.le).trans (positiveZeroCount_cap hRH ht hl)
  rw [le_div_iff₀ (mul_pos zero_lt_two Real.pi_pos)] at hb
  have hp :=
    mul_le_mul_of_nonneg_left Real.pi_gt_three.le
      (show (0 : ℝ) ≤ (positiveZeros T).card from Nat.cast_nonneg _)
  linarith only [hp, hb, ht]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
