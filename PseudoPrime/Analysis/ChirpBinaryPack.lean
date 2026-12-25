/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PackedCycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Balanced assembly of fixed-width transform words -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Place 2^d digits starting at index a in consecutive 200-bit fields.
Balanced shifts keep the reduction depth logarithmic in the word length. -/
def binaryPack (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => binaryPack f a d + (binaryPack f (a + 2 ^ d) d <<< (200 * 2 ^ d))

/-- Moving the second half by n digits multiplies each summand by the radix
at n. Expand shifts into powers and split the exponent. -/
private theorem digit_shift (x i n : ℕ) :
    x * meshRadix (n + i) = x * meshRadix i * 2 ^ (200 * n) := by
  simp only [meshRadix, Nat.shiftLeft_eq, one_mul, Nat.mul_add, pow_add]
  rw [Nat.mul_comm (2 ^ (200 * n)), Nat.mul_assoc]

/-- The finite sum and balanced algorithm agree for any starting index.
Split the finite type into its two equal halves at each induction step. -/
theorem binary_pack_eq (f : ℕ → ℕ) (a d : ℕ) :
    binaryPack f a d = meshPack (fun i : Fin (2 ^ d) ↦ f (a + i.val)) := by
  induction d generalizing a with
  | zero =>
    rw [binaryPack, pow_zero, meshPack, Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, meshRadix,
      Nat.mul_zero, Nat.shiftLeft_zero, Nat.mul_one]
  | succ d ih =>
    rw [binaryPack, ih, ih, Nat.shiftLeft_eq, pow_succ, Nat.mul_two]
    simp only [meshPack, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_mul,
      Nat.add_assoc, digit_shift]

end PseudoPrime.Analysis
