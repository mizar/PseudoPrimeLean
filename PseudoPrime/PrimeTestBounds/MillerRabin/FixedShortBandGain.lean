/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRaw
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortReadMesh
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGainSlice

/-! # Separating the fixed signed score from the gains at covered bases -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Unrestricted contribution at a knot before covering any bases. -/
def bandFree (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  min (3 * bandMesh v i) (-bandMesh v i)

/-- Positive part recovered four times at covered bases. -/
def bandBonus (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  max (bandMesh v i) 0

/-- Sum the positive parts for every power of a base at most m. -/
def bandGain (v : ℕ → ℤ) (m : ℕ) : ℤ :=
  directPairs fun p e ↦ if p ≤ m then (directRecord p e).dot (bandBonus v) else 0

private theorem split_raw (b : DirectSplit) (v : ℕ → ℤ) (m p : ℕ) :
    b.bandRaw v m p = b.dot (bandFree v) + 4 * (if p ≤ m then b.dot (bandBonus v) else 0) := by
  by_cases h : p ≤ m
  · simp only [DirectSplit.bandRaw, DirectSplit.dot, knotTrace, ite_eq_left h, bandFree, bandBonus]
    rw [knot_gain 3 (bandMesh v b.i), knot_gain 3 (bandMesh v (b.i + 1))]
    simp only [Nat.cast_ofNat]
    ring
  · simp only [DirectSplit.bandRaw, DirectSplit.dot, knotTrace, ite_eq_right h, bandFree, mul_zero,
      add_zero, Nat.cast_ofNat]

/-- All cutoffs for one signed row share the same mesh dot product.
Only the gain depends on the covered bases. -/
theorem band_raw_eq (v : ℕ → ℤ) (m : ℕ) :
    bandRawSum v m = meshDot (bandFree v) + 4 * bandGain v m := by
  simp only [bandRawSum, split_raw, direct_pairs_add, direct_pairs_mul, direct_mesh_dot, bandGain]

private theorem covered_slots (f : ℕ → ℤ) (m : ℕ) :
    liveSum (fun i ↦ if 1001 + 2 * i ≤ m then f i else 0) 17 0 directMask =
      liveSum f 17 0 (directMask % 2 ^ ((m - 999) / 2)) := by
  rw [live_sum_eq, live_sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 1001 + 2 * i ≤ m <;>
    simp only [Nat.testBit_mod_two_pow, slot_lt, Nat.zero_add, h, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, ite_self]

/-- At cutoff m keep only the odd sieve slots through m, the covered
small primes and the proper powers whose bases are covered. -/
theorem band_gain_small (v : ℕ → ℤ) (m : ℕ) :
    bandGain v m =
      ((∑ p ∈ directSmall, if p ≤ m then (directRecord p 1).dot (bandBonus v) else 0) +
          liveSum (fun i ↦ (directRecord (1001 + 2 * i) 1).dot (bandBonus v)) 17 0
            (directMask % 2 ^ ((m - 999) / 2))) +
        ∑ x ∈ directPowers, if x.2 ≤ m then (directRecord x.2 x.1).dot (bandBonus v) else 0 := by
  rw [bandGain, directPairs, directPrimeSum, covered_slots]

end PseudoPrime.PrimeTestBounds.MillerRabin
