/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorInteger
import Mathlib.Tactic.Linarith

/-! # Short logarithm certificates with an unchanged interval test -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Each extra term consumes at most the decrease in the geometric remainder.
Taking absolute values handles both signs of the normalized displacement. -/
private theorem log_term_budget (x : ℚ) (n : ℕ) (hx : |x| < 1) :
    |x ^ (n + 1) / ((n : ℚ) + 1)| ≤ rationalLogRemainder x n - rationalLogRemainder x (n + 1) := by
  have hd : 1 ≤ (n : ℚ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [rationalLogRemainder, rationalLogRemainder, ← sub_div, pow_succ _ (n + 1), ← mul_one_sub,
    mul_div_cancel_right₀ _ (sub_pos.mpr hx).ne', abs_div, abs_pow,
    abs_of_nonneg (zero_le_one.trans hd)]
  exact div_le_self (pow_nonneg (abs_nonneg x) _) hd

/-- One Taylor step only tightens a verified pair of rational bounds.
The new term changes either endpoint by at most the remainder saved. -/
private theorem log_check_step {N lo hi : ℚ} {j n : ℕ}
    (h : rationalLogIntervalCheck N j n lo hi = true) :
    rationalLogIntervalCheck N j (n + 1) lo hi = true := by
  unfold rationalLogIntervalCheck at h ⊢
  replace h := of_decide_eq_true h
  apply decide_eq_true
  unfold rationalLogLower rationalLogUpper at h ⊢
  have ht := abs_le.mp (log_term_budget _ n h.2.1)
  refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> rw [rationalLogSeries, Finset.sum_range_succ, ← rationalLogSeries]
  · linarith only [ht.2, h.2.2.1]
  · linarith only [ht.1, h.2.2.2]

/-- If the interval check passes using k terms, it passes using any n at least k.
Induction transfers shorter certificates to callers with a fixed term count. -/
theorem rational_log_check_mono {N lo hi : ℚ} {j k n : ℕ} (hkn : k ≤ n)
    (h : rationalLogIntervalCheck N j k lo hi = true) :
    rationalLogIntervalCheck N j n lo hi = true := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact log_check_step ih

/-- Try at most k terms before the n-term test. Only a failed comparison
requires the full polynomial. The result agrees with the original check
even for an invalid displacement, an empty series or a rejected interval. -/
def rationalLogCheckFirst (N : ℚ) (j n k : ℕ) (lo hi : ℚ) : Bool :=
  if rationalLogIntervalCheckFast N j (min k n) lo hi then true
  else rationalLogIntervalCheckFast N j n lo hi

/-- A successful first comparison implies the n-term check by monotonicity.
If the short interval is inconclusive, the exact integer series settles it. -/
theorem rational_log_check_first_eq (N : ℚ) (j n k : ℕ) (lo hi : ℚ) :
    rationalLogCheckFirst N j n k lo hi = rationalLogIntervalCheck N j n lo hi := by
  simp only [rationalLogCheckFirst, rational_log_check_fast_eq]
  split
  · rename_i h
    exact (rational_log_check_mono (min_le_right k n) h).symm
  · rfl

end PseudoPrime.Analysis
