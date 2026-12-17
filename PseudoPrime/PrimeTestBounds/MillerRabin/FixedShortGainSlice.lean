/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGain
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers

/-! # Sieve slices for successive prime-base cutoffs -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem slot_lt (m i : ℕ) : i < (m - 999) / 2 ↔ 1001 + 2 * i ≤ m := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by decide)]
  by_cases h : 999 ≤ m
  · rw [Nat.le_sub_iff_add_le h]
    constructor <;> intro hh <;> linarith only [hh]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    constructor <;> intro hh <;> linarith only [hh, h]

/-- Select just the odd prime bases in (m,n] by clearing the low bits
of the sieve prefix through n. This also handles a reversed interval. -/
def gainMask (m n : ℕ) : ℕ :=
  let z := directMask % 2 ^ ((n - 999) / 2)
  z ^^^ (z % 2 ^ ((m - 999) / 2))

private theorem gain_slots (a : ShortRow) (m n : ℕ) :
    liveSum
        (fun i ↦
          if m < 1001 + 2 * i ∧ 1001 + 2 * i ≤ n then (directRecord (1001 + 2 * i) 1).gain a else 0)
        17 0 directMask =
      liveSum (fun i ↦ (directRecord (1001 + 2 * i) 1).gain a) 17 0 (gainMask m n) := by
  rw [live_sum_eq, live_sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  have he : m < 1001 + 2 * i ↔ ¬1001 + 2 * i ≤ m := not_le.symm
  by_cases hl : 1001 + 2 * i ≤ m <;> by_cases hu : 1001 + 2 * i ≤ n <;>
    simp only [gainMask, Nat.testBit_xor, Nat.testBit_mod_two_pow, slot_lt, Nat.zero_add, he, hl,
      hu, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_self, Bool.xor_false,
      Bool.false_eq_true, not_true_eq_false, not_false_eq_true, true_and, false_and, ite_true,
      ite_false, ite_self]

/-- Primes at most 1000 and all proper powers have small bases. Once
m reaches 1000 only the shifted odd prime sieve can contribute. -/
theorem direct_gain_slice (a : ShortRow) {m : ℕ} (hm : 1000 ≤ m) (n : ℕ) :
    directGain a m n =
      liveSum (fun i ↦ (directRecord (1001 + 2 * i) 1).gain a) 17 0 (gainMask m n) := by
  have hs (p : ℕ) (hp : p ∈ directSmall) : ¬m < p :=
    not_lt.mpr ((Nat.le_of_lt_succ ((direct_small_iff p).mp hp).1).trans hm)
  have ht (x : ℕ × ℕ) (hx : x ∈ directPowers) : ¬m < x.2 :=
    not_lt.mpr ((Nat.le_of_lt_succ ((power_iff x.1 x.2).mp hx).1.1).trans hm)
  rw [directGain, directPairs, directPrimeSum, gain_slots]
  rw [Finset.sum_eq_zero (fun p hp ↦ ite_eq_right (not_and.mpr fun h _ ↦ hs p hp h)), zero_add,
    Finset.sum_eq_zero (fun x hx ↦ ite_eq_right (not_and.mpr fun h _ ↦ ht x hx h)), add_zero]

end PseudoPrime.PrimeTestBounds.MillerRabin
