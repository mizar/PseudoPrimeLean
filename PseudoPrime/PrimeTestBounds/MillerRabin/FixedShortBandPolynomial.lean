/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandError

/-! # Exact odd moments and the rational sine sum -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Accumulate the first m weighted differences of powers of
successive integer endpoints. The full moment uses m = 800. -/
def bandPower (z : ℕ → ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => bandPower z k m + z (800 + m) * (((m : ℤ) + 1) ^ k - (m : ℤ) ^ k)

/-- The rational sine sum uses one integer moment for each odd
power. The 100 in the denominator is the reciprocal grid width. -/
def bandPolynomial (z : ℕ → ℤ) (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => bandPolynomial z t n +
      2 * (-1 : ℚ) ^ n * (t / 100) ^ (2 * n + 1) * bandPower z (2 * n + 1) 800 /
        Nat.factorial (2 * n + 1)

private theorem band_power_cast (z : ℕ → ℤ) (k m : ℕ) :
    (bandPower z k m : ℝ) = ∑ i ∈ Finset.range m,
      (z (800 + i) : ℝ) * (((i : ℝ) + 1) ^ k - (i : ℝ) ^ k) := by
  induction m with
  | zero => rw [bandPower, Int.cast_zero, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [bandPower, Int.cast_add, ih, Finset.sum_range_succ]
    push_cast
    rfl

/-- Exchanging the two finite sums factors out the frequency
powers. The certificate therefore checks only 800 integer terms
per coefficient, independent of the number of frequencies. -/
theorem band_polynomial_eq (z : ℕ → ℤ) (t : ℚ) (n : ℕ) :
    (bandPolynomial z t n : ℝ) =
      bandDifferences (fun i ↦ (z i : ℝ)) (bandSine n) t := by
  induction n with
  | zero =>
    simp only [bandPolynomial, Rat.cast_zero, bandDifferences, bandSine, Finset.range_zero,
      Finset.sum_empty, sub_zero, mul_zero, Finset.sum_const_zero]
  | succ n ih =>
    rw [bandPolynomial, Rat.cast_add, ih]
    push_cast
    rw [band_power_cast, Finset.mul_sum, Finset.sum_div, bandDifferences, bandDifferences,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [bandSine, Finset.sum_range_succ, mul_pow]
    ring

end PseudoPrime.PrimeTestBounds.MillerRabin
