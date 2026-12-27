/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PhasePower
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An elementary binomial estimate for the phase lag -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The k-th binomial coefficient for N+k−1 is bounded by the
partial binomial sum for N+k. Apply the exponential estimate to that
sum to obtain a closed lag bound without expanding any factorials. -/
private theorem phase_choose_le (N k : ℕ) :
    ((N + k - 1).choose k : ℝ) ≤ (Real.exp 1 / k * ((N + k : ℕ) : ℝ)) ^ k := by
  have h := Nat.choose_le_choose k (Nat.sub_le (N + k) 1)
  refine (Nat.cast_le.mpr h).trans (le_trans ?_ (Real.sum_choose_le_exp_pow (Nat.le_add_left k N)))
  exact
    Finset.single_le_sum (fun i _ => Nat.cast_nonneg ((N + k).choose i))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- If N ≤ W/3 and 32k ≤ W, then e(N+k) ≤ W. This
choice absorbs the exponential factor in the binomial estimate. -/
private theorem phase_exp_scale {W : ℝ} {N k : ℕ} (hn : (N : ℝ) ≤ W / 3) (hk : 32 * (k : ℝ) ≤ W) :
    Real.exp 1 * ((N + k : ℕ) : ℝ) ≤ W := by
  have he : Real.exp 1 ≤ 68 / 25 := by linarith only [Real.exp_one_lt_d9]
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (N + k))).trans ?_
  rw [Nat.cast_add]
  linarith only [hn, hk, Nat.cast_nonneg (α := ℝ) k]

/-- For N ≤ W/3 and 1 ≤ k ≤ W/32 the search over lags has upper
bound 2(W/k)^k. Monotonicity and the exponential binomial estimate
eliminate both a cardinality and a binomial coefficient. -/
theorem phaseLagLimit_le {W : ℝ} {N k : ℕ} (hn : (N : ℝ) ≤ W / 3) (hk : 0 < k)
    (hs : 32 * (k : ℝ) ≤ W) : (phaseLagLimit N k : ℝ) ≤ 2 * (W / k) ^ k := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [phaseLagLimit, Nat.cast_mul, Nat.cast_two]
  refine
    mul_le_mul_of_nonneg_left ((phase_choose_le N k).trans (pow_le_pow_left₀ ?_ ?_ k)) zero_le_two
  · exact mul_nonneg (div_nonneg (Real.exp_pos 1).le hp.le) (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (phase_exp_scale hn hs) hp.le

end PseudoPrime.Analysis
