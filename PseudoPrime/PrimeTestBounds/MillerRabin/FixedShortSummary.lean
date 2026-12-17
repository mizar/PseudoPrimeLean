/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBatch
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBatch

/-! # Combining direct batches with different initial mesh indices -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checksum records the total weight with an overflow guard, the
packed mesh weights, and the rounding allowance. Start the radix expansion
at d to keep the integers short for large primes. -/
def DirectSplit.summary (b : DirectSplit) (d : ℕ) : ℤ × ℤ × ℤ :=
  (b.cost d 38721, b.pack d, b.err)

/-- Move the first digit of a local batch to index d while leaving the
guard and rounding totals unchanged. -/
def shiftSummary (d : ℕ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1, x.2.1 * (2 ^ 96 : ℤ) ^ d, x.2.2)

private theorem summary_shift (b : DirectSplit) {d : ℕ} (hl : d ≤ b.i) (hu : b.i < 38720) :
    b.summary 0 = shiftSummary d (b.summary d) := by
  have h : b.i + 1 < 38721 := Nat.succ_lt_succ hu
  have h' := h.trans_le (Nat.le_add_left 38721 d)
  simp only [DirectSplit.summary, DirectSplit.cost, shiftSummary, Nat.zero_le, hl, h, h', and_self,
    ite_true, DirectSplit.pack, Nat.sub_zero, mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

/-- Sum the batch data on one dyadic interval of the odd prime sieve.
The interval starts at odd slot a and contains 2^k slots, including
composites. Only live slots are evaluated. -/
def slotSummary (k a d : ℕ) : ℤ × ℤ × ℤ :=
  liveSum (fun i ↦ (directRecord (1001 + 2 * i) 1).summary d) k a (directMask >>> a)

private def slots (k a : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun j ↦ directMask.testBit (a + j)

private theorem slots_eq (k a d : ℕ) :
    slotSummary k a d = ∑ j ∈ slots k a, (directRecord (1001 + 2 * (a + j)) 1).summary d := by
  simp only [slotSummary, slots, Finset.sum_filter, live_sum_eq, Nat.testBit_shiftRight]

private theorem slots_valid {k a j : ℕ} (hj : j ∈ slots k a) :
    (directRecord (1001 + 2 * (a + j)) 1).i < 38720 := by
  obtain ⟨hl, hp⟩ := (direct_mask_iff _).mp (Finset.mem_filter.mp hj).2
  exact
    (direct_record_valid _ _
        ⟨hp, Nat.one_pos, by
          rw [pow_one]; linarith only [hl]⟩).1

/-- The guard and the global position theorem justify shifting a block
back to index zero. The hypothesis is checked once for each local batch. -/
theorem slot_summary_shift (k a d : ℕ) (h : (slotSummary k a d).1 < 2 ^ 96) :
    slotSummary k a 0 = shiftSummary d (slotSummary k a d) := by
  rw [slots_eq, Prod.fst_sum] at h
  rw [slots_eq, slots_eq]
  have he (j : ℕ) (hj : j ∈ slots k a) :=
    summary_shift (directRecord (1001 + 2 * (a + j)) 1)
      (deposit_all (b := fun t ↦ directRecord (1001 + 2 * (a + t)) 1) (d := d) (n := 38721) h hj).1
      (slots_valid hj)
  rw [Finset.sum_congr rfl he]
  apply Prod.ext
  · simp only [Prod.fst_sum, shiftSummary]
  · apply Prod.ext
    · simp only [Prod.fst_sum, Prod.snd_sum, shiftSummary, Finset.sum_mul]
    · simp only [Prod.snd_sum, shiftSummary]

/-- Adjacent dyadic batches with the same initial digit combine by
componentwise addition. This can be iterated up to the complete sieve. -/
theorem slot_summary_add (k a d : ℕ) :
    slotSummary (k + 1) a d = slotSummary k a d + slotSummary k (a + 2 ^ k) d := by
  simp only [slotSummary, live_sum_eq, Nat.testBit_shiftRight, pow_succ, Nat.mul_two,
    Finset.sum_range_add, Nat.add_assoc]

end PseudoPrime.PrimeTestBounds.MillerRabin
