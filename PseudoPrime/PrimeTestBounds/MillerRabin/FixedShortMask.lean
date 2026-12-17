/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/


module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! # Packed prime enumeration in the direct prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Live odd slots start at 1001 and end at 179871. Intersect the
complement of the joint sieve with exactly those 89436 slots. -/
def directMask : ℕ :=
  let full := 2 ^ 89436 - 1
  full ^^^ (full &&& AnalyticNumberTheory.ThetaLeeNosal.jointCompositeMask 1000 89436)

/-- A live bit is exactly a prime at the corresponding odd position.
The right endpoint of the mask excludes every slot beyond the prefix. -/
theorem direct_mask_iff (i : ℕ) :
    directMask.testBit i = true ↔ i < 89436 ∧ (1001 + 2 * i).Prime := by
  by_cases hi : i < 89436
  · have he := AnalyticNumberTheory.ThetaLeeNosal.joint_composite_mask_iff
      (by decide : 1000 % 2 = 0) hi (by linarith only [Nat.zero_le i]) (by linarith only [hi])
    rw [and_iff_right hi]
    simp only [directMask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi, Bool.true_and, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff]
    exact (not_congr he).trans not_not
  · rw [show (i < 89436 ∧ (1001 + 2 * i).Prime) = False from propext
        (iff_false_intro fun h ↦ hi h.1)]
    simp only [directMask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_false hi, Bool.false_and, Bool.false_xor, Bool.false_eq_true]

variable {R : Type*} [AddCommMonoid R]

/-- Sum weights f at the live positions of a block of 2^d bits starting
at offset a. Skipping zero blocks avoids visiting their inactive leaves. -/
def liveSum (f : ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, a, z => if z.testBit 0 then f a else 0
  | d + 1, a, z =>
    if z = 0 then 0 else
      liveSum f d a (z % 2 ^ (2 ^ d)) + liveSum f d (a + 2 ^ d) (z >>> (2 ^ d))

/-- The split recursion has the same sum as a filter of all bit indices.
The lower half uses a remainder and the upper half a shift. -/
theorem live_sum_eq (f : ℕ → R) (d a z : ℕ) :
    liveSum f d a z =
      ∑ i ∈ Finset.range (2 ^ d), if z.testBit i then f (a + i) else 0 := by
  induction d generalizing a z with
  | zero => rw [liveSum, pow_zero, Finset.sum_range_one, add_zero]
  | succ d ih =>
    rw [liveSum]
    split
    · next h =>
      subst z
      simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false, Finset.sum_const_zero]
    · rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ih, ih]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
      · intro i hi
        rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]
      · intro i _
        rw [Nat.testBit_shiftRight, Nat.add_assoc]

/-- All small primes are represented by the certified joint basis. -/
def directSmall : Finset ℕ :=
  AnalyticNumberTheory.JointChebyshev.basePrimes.toList.toFinset

private theorem direct_small_iff (p : ℕ) :
    p ∈ directSmall ↔ p < 1001 ∧ p.Prime := by
  rw [directSmall, List.mem_toFinset, Array.mem_toList_iff,
    ← AnalyticNumberTheory.JointChebyshev.baseHas_iff,
    AnalyticNumberTheory.JointChebyshev.baseHas, Array.contains_iff_mem]

/-- The small prime basis has 168 distinct entries, including two. -/
theorem direct_small_count : directSmall.card = 168 := by
  have hn : AnalyticNumberTheory.JointChebyshev.basePrimes.toList.Nodup := by decide +kernel
  rw [directSmall, List.toFinset_card_of_nodup hn]
  decide +kernel

/-- Counting the live slots of the packed sieve gives the remaining
16159 primes. The recursion has depth 17, including the zero padding. -/
theorem direct_mask_count : liveSum (fun _ ↦ (1 : ℕ)) 17 0 directMask = 16159 := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
