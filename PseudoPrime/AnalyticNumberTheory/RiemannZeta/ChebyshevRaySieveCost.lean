/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRaySieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quantitative sieve cost for the parameter log x minus seven -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Bound exp(−7/2) from above by 0.0303. Square once, then
compare the seventh power of the known rational lower bound
for e. This keeps the sieve cost computation rational. -/
private theorem exp_neg_seven_half : Real.exp (-(7 / 2)) ≤ 0.0303 := by
  have hp := pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_d9.le 7
  have he : Real.exp (7 / 2) ^ 2 = Real.exp 1 ^ 7 := by
    rw [sq, ← Real.exp_add, ← Real.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hh : 1 ≤ (0.0303 * Real.exp (7 / 2)) ^ 2 := by
    rw [mul_pow, he]
    linarith only [hp]
  have hn := mul_pos (by norm_num only : (0 : ℝ) < 0.0303) (Real.exp_pos (7 / 2))
  nlinarith only [hh, hn]

/-- For L ≥ 60 the first part of the sieve cost at L−7, multiplied
by L², is at most 8.98 exp(L/2). Compare L−7 to 53L/60 and factor
out the fixed exponential exp(−7/2). -/
private theorem sieve_cost_first {L : ℝ} (hl : 60 ≤ L) :
    231.04 * Real.exp ((L - 7) / 2) / (L - 7) ^ 2 * L ^ 2 ≤ 8.98 * Real.exp (L / 2) := by
  have h0 : 0 < L - 7 := by linarith only [hl]
  have hr :=
    pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ 53 * L / 60)
      (by linarith only [hl] : 53 * L / 60 ≤ L - 7) 2
  have he :=
    mul_le_mul_of_nonneg_left exp_neg_seven_half
      (mul_nonneg (Real.exp_pos (L / 2)).le (sq_nonneg L))
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h0 2), sub_div, sub_eq_add_neg, Real.exp_add]
  linarith only [he, mul_le_mul_of_nonneg_left hr (Real.exp_pos (L / 2)).le,
    mul_nonneg (Real.exp_pos (L / 2)).le (sq_nonneg L)]

/-- For L ≥ 60 the smaller exponential term in the sieve cost,
multiplied by L², is at most 0.02 exp(L/2). Compare exp(L/4)
to 50 L² by squaring and using the established exponential lower
bound, then factor the two exponentials. -/
private theorem sieve_cost_second {L : ℝ} (hl : 60 ≤ L) :
    Real.exp ((L - 7) / 4) * L ^ 2 ≤ 0.02 * Real.exp (L / 2) := by
  have he : Real.exp (L / 4) ^ 2 = Real.exp (L / 2) := by
    rw [sq, ← Real.exp_add, show L / 4 + L / 4 = L / 2 by ring]
  have hh : 50 * L ^ 2 ≤ Real.exp (L / 4) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [he]
    linarith only [ray_exp_lower hl, pow_nonneg (by linarith only [hl] : 0 ≤ L) 4]
  have hd := Real.exp_le_exp.mpr (by linarith only : (L - 7) / 4 ≤ L / 4)
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg L),
    mul_le_mul_of_nonneg_left hh (Real.exp_pos (L / 4)).le]

/-- For every x ≥ exp(60) the cost at u = log x − 7 times (log x)²
is at most 9√x. Add the two exponential estimates. This controls
the term in the width that is independent of the local increment. -/
theorem ray_sieve_cost_le {x : ℝ} (hx : Real.exp 60 ≤ x) :
    raySieveCost (Real.log x - 7) * Real.log x ^ 2 ≤ 9 * Real.sqrt x := by
  have hl := (psi_ray_threshold hx).1
  have he : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.exp_half, Real.exp_log ((Real.exp_pos _).trans_le hx)]
  rw [raySieveCost, add_mul, ← he]
  linarith only [sieve_cost_first hl, sieve_cost_second hl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
