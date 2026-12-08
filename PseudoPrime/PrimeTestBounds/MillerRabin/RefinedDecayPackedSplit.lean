/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import Mathlib.Data.Nat.Bitwise

/-! # Balanced packing for the decay part of the spline input -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Pack a decay range by dividing it in half at each level. The final
sample from the left half supplies the initial value of the right half. -/
def refinedDecayPackedSplit : ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, n, seed => refinedPackDecay n seed
  | depth + 1, n, seed =>
    let m := n / 2
    let left := refinedDecayPackedSplit depth m seed
    let right := refinedDecayPackedSplit depth (n - m) left.2
    (left.1 + (right.1 <<< (128 * m)), right.2)

/-- The balanced evaluator gives the exact packed word and terminal sample
for any split depth, since each concatenation uses the original digit order. -/
theorem refined_decay_packed_split_eq (depth n : ℕ) (seed : ℤ) :
    refinedDecayPackedSplit depth n seed = refinedPackDecay n seed := by
  induction depth generalizing n seed with
  | zero => rfl
  | succ depth
    ih =>
    have h : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self _ _)
    have he := refined_pack_decay_append (n / 2) (n - n / 2) seed
    rw [h] at he
    rw [refinedDecayPackedSplit]
    simp only [ih, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 128) ^ (n / 2))]
    exact he.symm

end PseudoPrime.PrimeTestBounds.MillerRabin
