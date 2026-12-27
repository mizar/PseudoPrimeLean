/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleSigns
public import PseudoPrime.NumberTheory.QuadraticCharacterConductor
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic.Ring

/-! # Simultaneous evaluation at the three pair levels

Use each Jacobi character at its own level, retaining its values at nonunits
of the full three-factor modulus.
-/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For three nonzero levels with odd pair products, the real parts of the
three pair-level Jacobi characters sum to at least minus one at every integer.
Evaluate at the original levels and apply Jacobi multiplicativity. No unit
assumption is needed; this supplies the simultaneous Euler-tail estimate. -/
theorem pair_character_sum_ge_neg_one (a : ℤ) (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Odd (p * q)) (hpr : Odd (p * r)) (hqr : Odd (q * r)) :
    (-1 : ℝ) ≤
      (NumberTheory.complexJacobiNumeratorCharacter (p * q) hpq a).re +
        (NumberTheory.complexJacobiNumeratorCharacter (p * r) hpr a).re +
        (NumberTheory.complexJacobiNumeratorCharacter (q * r) hqr a).re := by
  rw [NumberTheory.complexJacobiNumeratorCharacter_apply_int,
    NumberTheory.complexJacobiNumeratorCharacter_apply_int,
    NumberTheory.complexJacobiNumeratorCharacter_apply_int]
  exact jacobi_product_sum_ge_neg_one a p q r

end PseudoPrime.PrimeTestBounds.MillerRabin
