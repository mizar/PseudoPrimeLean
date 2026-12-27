/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reciprocal sum with its exact count correction -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At height 100 the logarithm is at most 5. Raise the
rational bound e ≥ 2.7 to the fifth power to estimate the
intercept of the tangent used for the reciprocal correction. -/
private theorem log_hundred_upper : Real.log 100 ≤ 5 := by
  apply (Real.log_le_iff_le_exp (by norm_num only)).mpr
  have h : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num only) h 5
  rw [← Real.exp_natCast_mul] at hp
  norm_num only [Nat.cast_ofNat, mul_one] at hp
  exact le_trans (by norm_num only) hp

/-- For T ≥ 100, the integrated count tail costs at most 1/(4T).
Use the tangent bound log T ≤ T/100 + 4 and cancel one positive
factor of T. This leaves 3/(2T) from the count constant 7/4. -/
private theorem count_anchor_tail {T : ℝ} (hT : 100 ≤ T) :
    (16 + 7 / 5 * Real.log T + 9 / 10) / T ^ 2 ≤ (1 / 4) / T := by
  have ht : 0 < T := by linarith only [hT]
  have h := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num only : (0 : ℝ) < 100))
  rw [Real.log_div ht.ne' (by norm_num only)] at h
  rw [div_le_iff₀ (sq_pos_of_pos ht), pow_two, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
  linarith only [h, log_hundred_upper, hT]

/-- At a positive cutoff, dividing the ordinary count by the cutoff
cancels the pointwise count discrepancy from the integrated formula.
Expand the main term so that the logarithm will be shifted by one. -/
private theorem count_div_identity {T : ℝ} (ht : 0 < T) :
    zeroCount T / T =
      zeroCountError T / T + (Real.log T - Real.log (2 * Real.pi) - 1) / Real.pi + (7 / 4) / T := by
  rw [zeroCountError, sub_div, add_div, mul_div_right_comm _ _ T, mul_div_cancel_right₀ _ ht.ne']
  ring

/-- The reciprocal main term minus the linear count term is a
shifted square plus 1/(2π). Use an exact identity before rounding
the final constant in the clamped bound. -/
private theorem reciprocal_shift_square (z : ℝ) :
    z ^ 2 / (2 * Real.pi) - (z - 1) / Real.pi =
      (z - 1) ^ 2 / (2 * Real.pi) + 1 / (2 * Real.pi) := by
  ring

/-- Under RH, at any real T ≥ 100, the reciprocal sum minus the
two-sided count divided by T is bounded by the shifted square
(log T−log(2π)−1)²/(2π) plus 0.1275 minus 1.5/T. Preserve the
pointwise count error until it cancels and use the 29-zero anchor.
This estimates the initial part of a signed reciprocal sum. -/
theorem reciprocal_sub_count_le (hRH : RiemannHypothesis) {T : ℝ} (hT : 100 ≤ T) :
    zeroReciprocalSum T - zeroCount T / T ≤
      (Real.log T - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) + 1275 / 10000 -
        (3 / 2) / T := by
  obtain ⟨hc, hs⟩ := reciprocal_anchor_of_RH hRH
  have h := (abs_le.mp (zeroReciprocalConstant_anchor_error hRH hT)).1
  have hp : 1 / (2 * Real.pi) ≤ 1592 / 10000 := by
    rw [div_le_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
    linarith only [Real.pi_gt_d6]
  rw [count_div_identity (by linarith only [hT] : 0 < T)]
  have he := reciprocal_shift_square (Real.log T - Real.log (2 * Real.pi))
  simp only [div_eq_mul_inv, mul_inv_rev] at h he hp ⊢
  have he' := count_anchor_tail hT
  simp only [div_eq_mul_inv] at he'
  linarith only [h, he, he', hp, zeroReciprocalConstant_le_sharp hRH hc hs]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
