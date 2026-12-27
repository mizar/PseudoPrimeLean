/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticPairSign
public import Mathlib.Tactic.Ring

/-! # Exact conductor logarithm sum for the three pair characters -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a product of three nonzero natural factors, the logarithms of the
three pair levels add to twice the logarithm of the product. Expand products
under the logarithm. This is the arithmetic conductor-saving identity. -/
theorem pair_level_log_sum {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hn : n = p * q * r) :
    Real.log (p * q : ℕ) + Real.log (p * r : ℕ) + Real.log (q * r : ℕ) = 2 * Real.log n := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [hn]
  simp only [Nat.cast_mul, Real.log_mul (mul_ne_zero hp hq) hr, Real.log_mul hp hq,
    Real.log_mul hp hr, Real.log_mul hq hr]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
