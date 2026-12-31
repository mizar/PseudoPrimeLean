/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-! # Integer evaluation of the exponential Taylor polynomial -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Store the numerator for powers zero through n over b^n n!.
For `b > 0`, this recurrence adds the next power of `a` after rescaling the
previous numerator. The signed input permits negative frequencies. -/
@[expose]
public def expTaylorNum (a : ℤ) (b : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => expTaylorNum a b n * ((n + 1 : ℕ) : ℤ) * b + a ^ (n + 1)

/-- Multiplication by the new denominator clears the last Taylor term.
Only the integer numerator recurrence remains after this identity. -/
private theorem exp_taylor_num_eq (x : ℚ) (n : ℕ) :
    (expTaylorNum x.num x.den n : ℚ) =
      (∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℚ)) *
        ((n.factorial : ℚ) * (x.den : ℚ) ^ n) := by
  induction n with
  | zero =>
    simp only [expTaylorNum, Int.cast_one, zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  | succ n
    ih =>
    have hn :=
      (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero : (x.den : ℚ) ≠ 0)).mp (Rat.num_div_den x)
    have hf : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [expTaylorNum, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_pow, hn, ih, Finset.sum_range_succ _ (n + 1), add_mul, ← mul_assoc (_ / _),
      div_mul_cancel₀ _ hf, Nat.factorial_succ, Nat.cast_mul, mul_pow]
    ring

/-- Evaluate the Taylor polynomial through degree n with a single rational
division. For every rational `x`, the denominator is positive. This supplies the exact
finite sums in the estimates at 656 and 663. -/
@[expose]
public def ratExpTaylor (n : ℕ) (x : ℚ) : ℚ :=
  (expTaylorNum x.num x.den n : ℚ) / ((n.factorial : ℚ) * (x.den : ℚ) ^ n)

/-- The integer calculation agrees with all n+1 terms of the original sum.
This equality can replace the polynomial in any signed weighted formula. -/
public theorem rat_exp_taylor_eq (n : ℕ) (x : ℚ) :
    ratExpTaylor n x = ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℚ) := by
  rw [ratExpTaylor, exp_taylor_num_eq, mul_div_cancel_right₀]
  exact
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr x.den_ne_zero))

/-- Evaluate the first n terms plus twice the next term, for any rational
argument x. This single quotient checks exponential upper bounds with a
separate analytic tail estimate. -/
@[expose]
public def ratExpCap (n : ℕ) (x : ℚ) : ℚ :=
  ((expTaylorNum x.num x.den n + x.num ^ n : ℤ) : ℚ) / ((n.factorial : ℚ) * (x.den : ℚ) ^ n)

/-- The last power occurs once in the Taylor numerator and once more in the cap.
Clearing the common denominator recovers the exact row predicate. -/
public theorem rat_exp_cap_eq (n : ℕ) (x : ℚ) :
    ratExpCap n x =
      (∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℚ)) + x ^ n / (n.factorial : ℚ) * 2 := by
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hx := (div_eq_iff hb).mp (Rat.num_div_den x)
  rw [ratExpCap, div_eq_iff (mul_ne_zero hf (pow_ne_zero _ hb)), Int.cast_add, Int.cast_pow,
    exp_taylor_num_eq, Finset.sum_range_succ, hx, mul_pow]
  have he :
    x ^ n * (x.den : ℚ) ^ n =
      x ^ n / (n.factorial : ℚ) * ((n.factorial : ℚ) * (x.den : ℚ) ^ n) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hf]
  rw [he]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
