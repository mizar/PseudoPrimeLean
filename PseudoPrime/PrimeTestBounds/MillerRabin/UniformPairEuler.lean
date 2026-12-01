/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local Euler denominators for the three Jacobi pairs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Three local signs determine the denominator of the unramified Euler factor. -/
public theorem pair_euler_denominator (a b c x : ℂ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (1 - x) * (1 - a * b * x) * (1 - a * c * x) * (1 - b * c * x) =
      if a = b ∧ b = c then (1 - x) ^ 4 else (1 - x ^ 2) ^ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [and_self, true_and, false_and, and_false, ite_true, ite_false] <;> ring

/-- At a prime dividing one conductor factor, only the other pair remains. -/
public theorem pair_ramified_euler_denominator (b c x : ℂ)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (1 - x) * (1 - b * c * x) = if b = c then (1 - x) ^ 2 else 1 - x ^ 2 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [ite_true, ite_false] <;> ring

end PseudoPrime.PrimeTestBounds.MillerRabin
