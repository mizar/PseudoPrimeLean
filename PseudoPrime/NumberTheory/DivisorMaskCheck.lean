/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Bitwise

/-! # Divisor masks for residue coverage

The prime bitmap and the unit product checker use the same doubling loop.
Keep proofs and modular arithmetic out of this file so that certificate blocks
depend only on the computation. -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- The bitset containing exactly the natural indices below the supplied bound.
Input: any natural bound. Output: the low `q` bits, including the empty mask at zero.
Role: state exact residue coverage without importing its soundness proof. -/
def fullMask (q : Nat) : Nat :=
  (1 <<< q) - 1

/-- Spread a bitset by adjoining shifted copies at successively doubled strides.
Input: an arbitrary level, stride and initial bitset; no validity assumptions are required.
Output: the iterated shift-and-union mask.
Role: construct submitted multiples efficiently for exact coverage checks. -/
def spreadMultiples : Nat → Nat → Nat → Nat
  | 0, _, bits => bits
  | k + 1, step, bits => spreadMultiples k (2 * step) (bits ||| (bits <<< step))

/-- Union the masks associated to submitted divisor/level pairs.
Input: an arbitrary list of pairs. Output: the union, starting each divisor mask at zero's bit.
Role: mark potential nonunits; separate validity and coverage checks justify every use. -/
def badMaskDoubling : List (Nat × Nat) → Nat
  | [] => 0
  | (d, k) :: ds => spreadMultiples k d 1 ||| badMaskDoubling ds

/-- Check that every submitted divisor is nontrivial and divides the modulus.
Input: a natural modulus and divisor/level pairs, with no trust in their construction.
Output: true exactly when each divisor is at least two and divides `q`.
Role: exclude unit-contaminating masks without requiring primality or complete factorization. -/
def divisorLevelCheck (q : Nat) (ds : List (Nat × Nat)) : Bool :=
  ds.all fun entry => Nat.ble 2 entry.1 && (q % entry.1 == 0)

end PseudoPrime.NumberTheory
