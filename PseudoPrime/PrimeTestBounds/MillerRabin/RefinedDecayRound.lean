/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Tactic.Linarith

/-! # Exact rounding at the spline decay ratio -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For the odd denominator 40961 there are no ties. Comparing the remainder
with 20480 shows that adding 20480 before integer division rounds exactly. -/
private theorem decay_round_eq (x : ℤ) : refinedRoundQuotient x 40961 = (x + 20480) / 40961 := by
  have hr := Int.emod_add_mul_ediv x 40961
  have hlo := Int.emod_nonneg x (by decide : (40961 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 40961)
  simp only [refinedRoundQuotient, Nat.cast_ofNat]
  by_cases h : x % 40961 ≤ 20480
  · have ht : 2 * (x % 40961) < 40961 := by linarith only [h]
    rw [ite_eq_left ht]
    exact
      ((Int.ediv_eq_iff_of_pos (by decide : (0 : ℤ) < 40961)).mpr
          ⟨by linarith only [hr, hlo], by linarith only [hr, h]⟩).symm
  · have ha := Int.add_one_le_of_lt (lt_of_not_ge h)
    have ht : 40961 < 2 * (x % 40961) := by linarith only [ha]
    rw [ite_eq_right (not_lt_of_ge ht.le), ite_eq_left ht]
    exact
      ((Int.ediv_eq_iff_of_pos (by decide : (0 : ℤ) < 40961)).mpr
          ⟨by linarith only [hr, ha], by linarith only [hr, hhi]⟩).symm

/-- For every nonnegative seed a single natural division implements the exact
rounded decay step. Both digit checks and energy checks use this identity. -/
public theorem decay_round_nat_eq (a : ℕ) :
    refinedRoundQuotient (40959 * (a : ℤ)) 40961 = (((20480 + 40959 * a) / 40961 : ℕ) : ℤ) := by
  simp only [decay_round_eq, Int.natCast_ediv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    add_comm (20480 : ℤ)]

end PseudoPrime.PrimeTestBounds.MillerRabin
