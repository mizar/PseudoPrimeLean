/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialFixedPointExecution

/-! # Finite Taylor sums with a vanishing tail -/

namespace PseudoPrime.Analysis

/-- Starting at term index k with integer term t, evaluate n terms
by downward rounding. Once t is zero every later term is zero. -/
@[expose]
public def expLowerTail (a b k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if t = 0 then 0 else t + expLowerTail a b (k + 1) (t * a / (b * (k + 1))) n

/-- Removing the first term gives the usual recurrence, even for a zero
term, since zero remains zero under the next multiplication and division. -/
private theorem lower_tail_step (a b k t n : ℕ) :
    expLowerTail a b k t (n + 1) = t + expLowerTail a b (k + 1) (t * a / (b * (k + 1))) n := by
  by_cases h : t = 0
  · subst t
    cases n <;> simp only [expLowerTail, ite_true, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
  · rw [expLowerTail, ite_eq_right h]

/-- The accumulated prefix and the shortened tail equal the full fixed-point
sum. Induction advances the state and keeps the discarded part exactly zero. -/
private theorem lower_tail_eq (a b scale n k : ℕ) :
    (expFixedPointLowerState a b scale k).2 +
        expLowerTail a b k (expFixedPointLowerState a b scale k).1 n =
      (expFixedPointLowerState a b scale (k + n)).2 := by
  induction n generalizing k with
  | zero => rw [expLowerTail, Nat.add_zero, Nat.add_zero]
  | succ n ih =>
    rw [lower_tail_step, ← Nat.add_assoc, Nat.add_succ k n, ← Nat.succ_add k n]
    exact ih (k + 1)

/-- For a signed numerator and a natural denominator, compute the fixed-point
lower bound at the given scale and length. Stop a nonnegative series when its
integer term vanishes. The reciprocal branch still uses the full upper bound. -/
@[expose]
public def expFixedPointSignedLowerShort (a : ℤ) (b scale n : ℕ) : ℕ :=
  if 0 ≤ a then expLowerTail a.toNat b 0 scale n
  else scale * scale / expFixedPointUpperSumFast (-a).toNat b scale n

/-- The shortened computation agrees with the full checker for all inputs.
In the nonnegative case apply the tail identity with the empty prefix. -/
public theorem exp_signed_lower_short_eq (a : ℤ) (b scale n : ℕ) :
    expFixedPointSignedLowerShort a b scale n = expFixedPointSignedLowerFast a b scale n := by
  rw [expFixedPointSignedLowerShort, expFixedPointSignedLowerFast]
  split
  · have h := lower_tail_eq a.toNat b scale n 0
    simpa only [expFixedPointLowerSumFast, expFixedPointLowerState, Nat.zero_add] using h
  · rfl

end PseudoPrime.Analysis
