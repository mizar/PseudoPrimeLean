/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Integer spacing checks for the center table -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check the lower endpoint bound and a gap of at least 2001 billionths
at index i. The last center has no successor to test. -/
private def centerGapCheck (i : ℕ) : Bool :=
  let m := centerInteger i
  Nat.ble (14 * 10 ^ 9) m &&
    (Nat.beq i 5499 || Nat.ble (Nat.add m 2001) (centerInteger (Nat.succ i)))

/-- Check all 5500 centers in 55 groups of 100. Two short traversals
keep the depth of kernel reduction independent of the full table length. -/
private def centerTableCheck : Bool :=
  (List.range 55).all fun k =>
    (List.range 100).all fun j => centerGapCheck (Nat.add (Nat.mul 100 k) j)

/-- The kernel verifies the integer tests for every group of the current table.
The proof exposes one Boolean result without any array in its type. -/
private theorem center_table_check : centerTableCheck = true := by
  decide +kernel

/-- The quotient and remainder of i by 100 locate one checked entry.
For i below 5500 both indices belong to the ranges in the group test. -/
private theorem center_check_at {i : ℕ} (hi : i < 5500) : centerGapCheck i = true := by
  have hr : i / 100 < 55 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr hi
  have hq := List.all_eq_true.mp center_table_check _ (List.mem_range.mpr hr)
  have hv := List.all_eq_true.mp hq _ (List.mem_range.mpr (Nat.mod_lt i (by decide : 0 < 100)))
  change centerGapCheck (100 * (i / 100) + i % 100) = true at hv
  rw [Nat.div_add_mod] at hv
  exact hv

/-- At every index below 5500 the numerator is at least 14 billion.
Read the first comparison to justify subtraction of the lower radius. -/
theorem center_integer_lower {i : ℕ} (hi : i < 5500) : 14 * 10 ^ 9 ≤ centerInteger i := by
  exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (center_check_at hi)).1

/-- For indices below 5499 the successor exists, so the second test gives
a gap of at least 2001 billionths between the integer numerators. -/
private theorem centers_apart {i : ℕ} (hi : i < 5499) :
    centerInteger i + 2001 ≤ centerInteger (i + 1) := by
  have h := (Bool.and_eq_true_iff.mp (center_check_at (Nat.lt_succ_of_lt hi))).2
  rcases Bool.or_eq_true_iff.mp h with he | he
  · exact False.elim (Nat.ne_of_lt hi (Nat.beq_eq.mp he))
  · exact Nat.ble_eq.mp he

/-- All 5500 rational centers are at least 14. Divide the checked lower bound
on each integer numerator by its positive denominator. -/
theorem lower_5500 : ∀ i : Fin 5500, 14 ≤ optimalCenter i.val := by
  intro i
  rw [optimalCenter]
  have h : (14 : ℚ) * 10 ^ 9 ≤ centerInteger i.val := by exact_mod_cast center_integer_lower i.isLt
  exact (le_div_iff₀ (by norm_num only)).mpr h

/-- Each of the 5499 gaps exceeds twice the radius. The integer margin of
one billionth yields strict growth after subtracting the index-dependent offsets. -/
theorem gaps_5500 :
    ∀ i : Fin 5499,
      optimalCenter i.val - i.val * (2 / 1000000 : ℚ) <
        optimalCenter (i.val + 1) - ↑(i.val + 1) * (2 / 1000000 : ℚ) := by
  intro i
  rw [optimalCenter, optimalCenter, Nat.cast_add, Nat.cast_one]
  have h : (centerInteger i.val : ℚ) + 2001 ≤ centerInteger (i.val + 1) := by
    exact_mod_cast centers_apart i.isLt
  linarith only [h]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
