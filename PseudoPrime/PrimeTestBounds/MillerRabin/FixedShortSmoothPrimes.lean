/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice

/-! # Reusing the direct prime sieve for the smooth product supply -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Count available primes from 20 through B in the direct prefix.
Use the small basis and clip the odd prime mask at the last allowed slot. -/
def smoothPrimeCount (B : ℕ) : ℕ :=
  (∑ p ∈ directSmall, if 20 ≤ p ∧ p ≤ B then 1 else 0) +
    liveSum (fun _ ↦ (1 : ℕ)) 17 0 (directMask % 2 ^ ((B - 999) / 2))

private theorem clip_prime_sum (B : ℕ) :
    liveSum (fun i ↦ if 20 ≤ 1001 + 2 * i ∧ 1001 + 2 * i ≤ B then 1 else 0)
      17 0 directMask =
      liveSum (fun _ ↦ (1 : ℕ)) 17 0 (directMask % 2 ^ ((B - 999) / 2)) := by
  rw [live_sum_eq, live_sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  have h := le_trans (by decide : 20 ≤ 1001) (Nat.le_add_right 1001 (2 * i))
  by_cases hu : 1001 + 2 * i ≤ B <;>
    simp only [Nat.testBit_mod_two_pow, slot_lt, Nat.zero_add, h, true_and, hu, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      ite_true, ite_false, ite_self]

/-- Every counted base is a distinct prime in the required interval.
The equality uses the exact filtered enumeration of the direct prefix. -/
theorem smooth_primes (B : ℕ) :
    ∃ s : Finset ℕ, smoothPrimeCount B = s.card ∧
      ∀ p ∈ s, p.Prime ∧ 20 ≤ p ∧ p ≤ B := by
  let t := (Finset.range 179872).filter Nat.Prime
  refine ⟨t.filter (fun p ↦ 20 ≤ p ∧ p ≤ B), ?_, ?_⟩
  · have he := direct_prime_sum (fun p ↦ if 20 ≤ p ∧ p ≤ B then (1 : ℕ) else 0)
    rw [directPrimeSum, clip_prime_sum] at he
    rw [smoothPrimeCount, ← he, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  · intro p hp
    obtain ⟨ht, hl⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp ht).2, hl⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
