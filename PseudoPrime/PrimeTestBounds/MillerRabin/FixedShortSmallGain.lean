/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice

/-! # Prefix updates on the certified small-prime basis -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Up to 1000 the prime part uses only the 168 small bases. Retain the
proper powers in the same update, with the cutoff applied to their bases. -/
theorem direct_gain_small (a : ShortRow) (m : ℕ) {n : ℕ} (h : n ≤ 1000) :
    directGain a m n =
      (∑ p ∈ directSmall, if m < p ∧ p ≤ n then (directRecord p 1).gain a else 0) +
      ∑ x ∈ directPowers, if m < x.2 ∧ x.2 ≤ n then
        (directRecord x.2 x.1).gain a else 0 := by
  rw [directGain, directPairs, directPrimeSum, live_sum_eq]
  have hu (i : ℕ) : ¬(m < 1001 + 2 * (0 + i) ∧ 1001 + 2 * (0 + i) ≤ n) := by
    intro hi
    linarith only [h, hi.2, Nat.zero_le i]
  simp only [hu, ite_false, ite_self, Finset.sum_const_zero, add_zero]

/-- An integer equality at one cutoff and the next exact gain give the
score at the next cutoff, without recomputing any earlier records. -/
theorem direct_score_update {a : ShortRow} {r m n : ℕ} (h : m ≤ n)
    {v w z : ℤ} (hv : directScore a r m = v) (hw : directGain a m n = w)
    (hz : v + (r + 1 : ℤ) * w = z) : directScore a r n = z := by
  rw [direct_score_step a r h, hv, hw, hz]

end PseudoPrime.PrimeTestBounds.MillerRabin
