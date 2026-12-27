/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountConjugation
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCountCost
import PseudoPrime.Analysis.PrecisePiLogBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A uniform count bound above exp 10 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The elementary lower bound e^10 ≥ 22000 follows by raising
the rational lower bound 2.718 to the tenth power. It quantifies
the count discrepancy at the lower endpoint. -/
private theorem exp_ten_lower : (22000 : ℝ) ≤ Real.exp 10 := by
  have h : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num only) h 10
  rw [← Real.exp_natCast_mul] at hp
  norm_num only [Nat.cast_ofNat, mul_one] at hp
  exact le_trans (by norm_num only) hp

/-- From u ≥ 10, the tangent inequality at 10 gives e^u ≥ 2200u.
This absorbs the constant and logarithmic terms in the zero count. -/
private theorem exp_linear_ten {u : ℝ} (hu : 10 ≤ u) : 2200 * u ≤ Real.exp u := by
  have hs : 0 ≤ u - 10 + 1 := by linarith only [hu]
  have h := mul_le_mul exp_ten_lower (Real.add_one_le_exp (u - 10)) hs (Real.exp_pos _).le
  rw [← Real.exp_add, show 10 + (u - 10) = u by ring] at h
  linarith only [h, hu]

/-- For T with log T ≥ 10 and T > 0, the count error 100 + 10 log T
costs at most 0.0288T/π. Use the linear bound for the exponential and
the rational upper bound for π to match the shifted count main term. -/
private theorem count_cap_error {T : ℝ} (ht : 0 < T) (hu : 10 ≤ Real.log T) :
    (100 + 10 * Real.log T) * Real.pi ≤ 288 / 10000 * T := by
  have hs := exp_linear_ten hu
  rw [Real.exp_log ht] at hs
  have hp : Real.pi ≤ 3142 / 1000 := by linarith only [Real.pi_lt_d6]
  have hb : 0 ≤ 100 + 10 * Real.log T := by linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left hp hb, hs, hu]

/-- For T > 0 with log T ≥ 10, RH gives π times the two-sided
closed count at most T(log T−2.809). Use the count remainder,
the precise lower bound for log π and the rational error allowance.
This caps a normalized phase even when its square is large. -/
theorem zeroCount_cap (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T) (hu : 10 ≤ Real.log T) :
    zeroCount T * Real.pi ≤ T * (Real.log T - 2809 / 1000) := by
  have hy : 1 ≤ T := by
    have h := Real.one_le_exp (show 0 ≤ Real.log T by linarith only [hu])
    rwa [Real.exp_log ht] at h
  have h := (abs_le.mp (count_remainder_bound hRH ht hy (le_refl T))).2
  rw [countRemainder, max_eq_left ht.le] at h
  have hd := mul_le_mul_of_nonneg_right h Real.pi_pos.le
  have he : ∀ a b : ℝ, 1 / Real.pi * a * b * Real.pi = a * b := by
    intro a b
    rw [mul_right_comm, mul_right_comm (1 / Real.pi) a, div_mul_cancel₀ _ Real.pi_pos.ne', one_mul]
  rw [sub_mul, he] at hd
  have hl : 18378 / 10000 ≤ Real.log (2 * Real.pi) := by
    rw [Real.log_mul (by norm_num only) Real.pi_pos.ne']
    linarith only [Real.log_two_gt_d9, Analysis.log_pi_ge_2096_div_1831]
  linarith only [count_cap_error ht hu, hd, mul_le_mul_of_nonneg_left hl ht.le]

/-- On RH, for T positive and log T ≥ 10 the closed positive
count is at most T(log T−2.809)/(2π). Use conjugation to divide
the two-sided estimate by two. -/
theorem positiveZeroCount_cap (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 10 ≤ Real.log T) :
    positiveZeroCount T ≤ T * (Real.log T - 2809 / 1000) / (2 * Real.pi) := by
  have h := zeroCount_cap hRH ht hu
  rw [zeroCount_eq_two_positive hRH ht.le] at h
  rw [le_div_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
  linarith only [h]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
