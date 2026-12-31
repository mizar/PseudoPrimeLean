/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Tactic.Ring

/-! # Integer evaluation of the logarithmic Taylor series -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The least common multiple of 1 through n, starting at one for the empty sum.
It clears all series denominators without retaining redundant factorial factors. -/
def logScale : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (logScale n) (n + 1)

/-- Each update takes the least common multiple of two positive integers.
The resulting scale is safe for the final rational division. -/
private theorem log_scale_pos (n : ℕ) : 0 < logScale n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

/-- Numerator of n logarithm terms for a/b, over s times b^n. Take b positive
and s divisible by each index through n. Sharing s across the recurrence
requires one exact quotient and a single factor of b at each step. -/
def logTaylorNum (a : ℤ) (b s : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => logTaylorNum a b s n * b + a ^ (n + 1) * ((s / (n + 1) : ℕ) : ℤ)

/-- Clearing a divisor of the common scale is exact in the rationals. -/
private theorem log_factor_eq {m n : ℕ} (h : m ∣ n) : (m : ℚ) * ((n / m : ℕ) : ℚ) = n := by
  rw [← Nat.cast_mul, Nat.mul_div_cancel' h]

/-- Clearing the common denominator in the finite series gives the integer recurrence.
The previous scale and the new index each divide the new scale. -/
private theorem log_taylor_num_eq (x : ℚ) {s n : ℕ} (hs : logScale n ∣ s) :
    (logTaylorNum x.num x.den s n : ℚ) = rationalLogSeries x n * ((s : ℚ) * (x.den : ℚ) ^ n) := by
  unfold rationalLogSeries
  induction n with
  | zero => simp only [logTaylorNum, Int.cast_zero, Finset.range_zero, Finset.sum_empty, zero_mul]
  | succ n
    ih =>
    have hx :=
      (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero : (x.den : ℚ) ≠ 0)).mp (Rat.num_div_den x)
    have hn : (n : ℚ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hp : logScale n ∣ s := (Nat.dvd_lcm_left (logScale n) (n + 1)).trans hs
    have hi : n + 1 ∣ s := (Nat.dvd_lcm_right (logScale n) (n + 1)).trans hs
    rw [logTaylorNum, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_pow, hx, ih hp, Finset.sum_range_succ, add_mul]
    congr 1
    · ring
    · rw [← log_factor_eq hi, Nat.cast_succ, ← mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ hn,
        mul_pow]
      ring

/-- Evaluate the n-term logarithm polynomial by a single rational division.
This exact value is used by both ends of the interval check. -/
def rationalLogSeriesFast (x : ℚ) (n : ℕ) : ℚ :=
  (logTaylorNum x.num x.den (logScale n) n : ℚ) / ((logScale n : ℚ) * (x.den : ℚ) ^ n)

/-- The common scale and denominator are nonzero, so the integer computation
agrees with the original finite sum for all rational displacements. -/
theorem rational_log_series_fast_eq (x : ℚ) (n : ℕ) :
    rationalLogSeriesFast x n = rationalLogSeries x n := by
  rw [rationalLogSeriesFast, log_taylor_num_eq x (dvd_refl (logScale n)), mul_div_cancel_right₀]
  exact
    mul_ne_zero (Nat.cast_ne_zero.mpr (log_scale_pos n).ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr x.den_ne_zero))

/-- Check the original logarithm interval using the shared integer numerator.
The positivity and displacement tests, log-two bounds and remainder are unchanged. -/
def rationalLogIntervalCheckFast (N : ℚ) (j n : ℕ) (lo hi : ℚ) : Bool :=
  let x := 1 - N / 2 ^ j
  let s := rationalLogSeriesFast x n
  let r := rationalLogRemainder x n
  decide
    (0 < N ∧
      |x| < 1 ∧
      lo ≤ (j : ℚ) * (6931471803 / 10000000000) - s - r ∧
      (j : ℚ) * (6931471808 / 10000000000) - s + r ≤ hi)

/-- The fast check has the original Boolean result, even on rejected inputs.
Substitution of the finite series lets existing soundness lemmas apply unchanged. -/
theorem rational_log_check_fast_eq (N : ℚ) (j n : ℕ) (lo hi : ℚ) :
    rationalLogIntervalCheckFast N j n lo hi = rationalLogIntervalCheck N j n lo hi := by
  apply Bool.eq_iff_iff.mpr
  simp only [rationalLogIntervalCheckFast, rationalLogIntervalCheck, decide_eq_true_eq]
  rw [rationalLogLower, rationalLogUpper, rational_log_series_fast_eq]

end PseudoPrime.Analysis
