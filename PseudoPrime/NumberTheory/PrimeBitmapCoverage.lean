/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.DivisorMaskSoundness
public import PseudoPrime.NumberTheory.PrimeResidueCoverage

/-! Sound bitmap coverage certificates with arbitrary nontrivial divisor masks.
Capped predicate bits are folded into residue positions. Divisor completeness and
primality are unnecessary: checked divisors only exclude known nonunits. -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- Union the low q bits of any chosen number of consecutive q-bit chunks. -/
def foldChunks (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, bits => (bits &&& fullMask q) ||| foldChunks q n (bits >>> q)

/-- Every residue is either covered by a capped bitmap bit or is a known nonunit. -/
def bitmapCoverageCheck (bits q cap : Nat) (ds : List (Nat × Nat)) : Bool :=
  divisorLevelCheck q ds &&
    (((foldChunks q (cap / q + 1) (bits &&& fullMask (cap + 1)) ||| badMaskDoubling ds) &&&
        fullMask q) ==
      fullMask q)

/-- Any chosen fuel is sound. More fuel is only needed for completeness. -/
theorem foldChunks_testBit_exists {q n bits a : Nat} (h : (foldChunks q n bits).testBit a = true) :
    ∃ j, j < n ∧ bits.testBit (j * q + a) = true := by
  induction n generalizing bits with
  | zero => simp only [foldChunks, Nat.zero_testBit, Bool.false_eq_true] at h
  | succ n ih =>
    rw [foldChunks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      exact ⟨0, Nat.zero_lt_succ n, by simpa only [Nat.zero_mul, Nat.zero_add] using h.1⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.add_left_comm,
        Nat.testBit_shiftRight] using hb

/-- Truncation, rather than a fuel bound, supplies the witness cap. -/
theorem truncated_testBit {bits cap p : Nat} (h : (bits &&& fullMask (cap + 1)).testBit p = true) :
    bits.testBit p = true ∧ p ≤ cap := by
  have hf : fullMask (cap + 1) = 2 ^ (cap + 1) - 1 := by
    simp only [fullMask, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.testBit_and, hf, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, Nat.le_of_lt_succ h.2⟩

/-- The bitmap-to-predicate bridge is independent of primality theory. -/
theorem foldChunks_witness {P : Nat → Prop} {q n bits cap a : Nat} (ha : a < q)
    (hbits : ∀ p, bits.testBit p = true → P p)
    (h : (foldChunks q n (bits &&& fullMask (cap + 1))).testBit a = true) :
    ∃ p, P p ∧ p % q = a ∧ p ≤ cap := by
  obtain ⟨j, _, hb⟩ := foldChunks_testBit_exists h
  obtain ⟨hp, hc⟩ := truncated_testBit hb
  refine ⟨j * q + a, hbits _ hp, ?_, hc⟩
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]

/-- Coverage can use any known-nonunit mask; exact unit-mask equality is unnecessary. -/
theorem coverage_witness {P : Nat → Prop} {q n bits cap bad a : Nat} (ha : a < q)
    (hbits : ∀ p, bits.testBit p = true → P p) (hbad : bad.testBit a = false)
    (hc :
      ((foldChunks q n (bits &&& fullMask (cap + 1)) ||| bad) &&& fullMask q == fullMask q) =
        true) :
    ∃ p, P p ∧ p % q = a ∧ p ≤ cap := by
  exact foldChunks_witness ha hbits (coverage_testBit ha hbad (beq_iff_eq.mp hc))

/-- Full arithmetic checker soundness, with primality represented by an abstract predicate. -/
theorem bitmapCoverageCheck_witness {P : Nat → Prop} {bits q cap a : Nat} {ds : List (Nat × Nat)}
    (ha : a < q) (hcop : Nat.Coprime a q) (hbits : ∀ p, bits.testBit p = true → P p)
    (hc : bitmapCoverageCheck bits q cap ds = true) : ∃ p, P p ∧ p % q = a ∧ p ≤ cap := by
  rw [bitmapCoverageCheck, Bool.and_eq_true] at hc
  exact coverage_witness ha hbits (badMaskDoubling_coprime hc.1 hcop) hc.2

/-- A sound prime bitmap and a successful coverage check give an integer-bounded
prime representative for every unit modulo a nonzero modulus. Extract the folded
bit witness and identify its residue using `ZMod.val`. The cap remains available
for divisor transfers independently of a later real-number bound. -/
theorem bitmapCoverageCheck_bounded {bits q cap : ℕ} [NeZero q] {ds : List (ℕ × ℕ)}
    (hbits : ∀ p, bits.testBit p = true → p.Prime) (hc : bitmapCoverageCheck bits q cap ds = true) :
    PrimeResidueCover q cap := by
  intro a
  obtain ⟨p, hp, hm, hcap⟩ :=
    bitmapCoverageCheck_witness (ZMod.val_lt (a : ZMod q)) (ZMod.val_coe_unit_coprime a) hbits hc
  exact ⟨p, hp, ZMod.val_injective q ((ZMod.val_natCast q p).trans hm), hcap⟩

end PseudoPrime.NumberTheory
