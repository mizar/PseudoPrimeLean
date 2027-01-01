/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.Loop

/-!
# Natural remainders for the BigNat Miller–Rabin pass condition

The evaluator squares modular residues. Unreduced powers appear only in the proposition
describing successful evaluation.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.BigNat

/-- The exponent decomposition required by both pass contracts.
The modulus argument here is n-1 or n+1, and the indicated quotient must be odd. -/
def Split (m s : ℕ) : Prop :=
  0 < s ∧ m % 2 ^ s = 0 ∧ (m / 2 ^ s) % 2 = 1

/-- Express the ordinary odd part by a quotient for the natural-residue contracts.
Use the factorization of m with the power of two on the right. -/
theorem quotient_eq_divMaxPow (m : ℕ) : m / 2 ^ padicValNat 2 m = Nat.divMaxPow m 2 := by
  exact
    Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
      (Nat.divMaxPow_mul_pow_padicValNat 2 m).symm

/-- A positive even m has a nontrivial two-adic split.
A zero exponent would identify the odd quotient with the even input. -/
theorem split_even {m : ℕ} (hm : m ≠ 0) (he : Even m) : Split m (padicValNat 2 m) := by
  have ho := oddPart_odd hm
  have hd := Nat.divMaxPow_mul_pow_padicValNat 2 m
  have hp : 0 < padicValNat 2 m := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, pow_zero, mul_one] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (hd.symm ▸ he)
  refine ⟨hp, Nat.mod_eq_zero_of_dvd ⟨Nat.divMaxPow m 2, hd.symm.trans (Nat.mul_comm _ _)⟩, ?_⟩
  rw [quotient_eq_divMaxPow]
  exact Nat.odd_iff.mp ho

/-- The arithmetic MR pass predicate for a natural base a.
The two alternatives are stated as remainders and quantify the witness exponent explicitly. -/
def MRPass (n a : ℕ) : Prop :=
  ∃ s,
    Split (n - 1) s ∧
      let d := (n - 1) / 2 ^ s
      a ^ d % n = 1 ∨ ∃ j < s, a ^ (d * 2 ^ j) % n = n - 1

/-- A successful base-a loop on an odd input above one supplies the MR pass witness.
Convert the fixed-base condition to natural remainders after exposing the odd quotient. -/
theorem mr_pass {n a : ℕ} (hn : 1 < n) (ho : Odd n)
    (hit : strongMillerRabinWithBaseLoop n a = true) : MRPass n a := by
  rw [strongMillerRabinWithBaseLoop_eq, strongMillerRabinWithBase_eq_true_iff] at hit
  refine ⟨_, split_even (Nat.sub_ne_zero_of_lt hn) (Nat.Odd.sub_odd ho (by decide)), ?_⟩
  rw [quotient_eq_divMaxPow]
  change
    (a : ZMod n) ^ Nat.divMaxPow (n - 1) 2 = 1 ∨
      ∃ j ∈ List.range (padicValNat 2 (n - 1)),
        (a : ZMod n) ^ (Nat.divMaxPow (n - 1) 2 * 2 ^ j) = (n : ZMod n) - 1 at hit
  rcases hit with h | ⟨j, hj, h⟩
  · left
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hn] at h
    exact h
  · refine Or.inr ⟨j, List.mem_range.mp hj, ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ← Nat.cast_sub hn.le,
      ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_one.trans hn) Nat.zero_lt_one)] at h
    exact h

end PseudoPrime.PrimeTest.BigNat
