/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Separation and lower reciprocal sum for the 29 certified ordinate windows -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Every lower bracket exceeds 14.13 and every upper bracket is below 98.85.
Check both rational bounds together before mapping them to the real line. -/
private theorem bracket_ends (i : Fin 29) :
    (1413 : ℝ) / 100 < lowZero100Lower i ∧ (lowZero100Lower i : ℝ) + 1 / 100 < 9885 / 100 := by
  have h : ∀ j, 1413 / 100 < lowZero100Lower j ∧ lowZero100Lower j + 1 / 100 < 9885 / 100 := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    And.intro (Rat.cast_lt (K := ℝ) |>.mpr (h i).1) (Rat.cast_lt (K := ℝ) |>.mpr (h i).2)

/-- The 28 adjacent pairs of rational left endpoints differ by more than 1.21.
This leaves a gap of 1.20 after accounting for the full bracket width. -/
private theorem bracket_gap (i : Fin 28) :
    (lowZero100Lower i.castSucc : ℝ) + 121 / 100 < lowZero100Lower i.succ := by
  have h : ∀ j : Fin 28, lowZero100Lower j.castSucc + 121 / 100 < lowZero100Lower j.succ := by
    decide +kernel
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr (h i)

/-- Any ordered selection in the certified windows has all gaps greater than 6/5.
Bound the next ordinate from below then use monotonicity for the later ones. -/
theorem lowZero100_gap {g : Fin 29 → ℝ} (hm : StrictMono g) (hl : LowZero100LowerBounds g)
    (hu : LowZero100UpperBounds g) {i j : Fin 29} (hij : i < j) : g i + 6 / 5 < g j := by
  have hi := (hij.trans_le (Fin.le_last j)).ne
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  have hkj : k.succ ≤ j := Nat.succ_le_of_lt hij
  exact
    lt_of_lt_of_le (by linarith only [hu k.castSucc, bracket_gap k, hl k.succ]) (hm.monotone hkj)

/-- Any selection in all 29 brackets lies strictly between 14.13 and 98.85.
The two endpoint comparisons place all shifted intervals below height 100. -/
theorem lowZero100_interior {g : Fin 29 → ℝ} (hl : LowZero100LowerBounds g)
    (hu : LowZero100UpperBounds g) (i : Fin 29) : 1413 / 100 < g i ∧ g i < 9885 / 100 := by
  exact ⟨(bracket_ends i).1.trans_le (hl i), (hu i).trans_lt (bracket_ends i).2⟩

/-- Even the largest allowed ordinates have a reciprocal sum exceeding 0.592.
Compute at the upper endpoints in the kernel and cast the inequality once. -/
private theorem upper_reciprocal :
    (74 : ℝ) / 125 < ∑ i : Fin 29, 1 / ((lowZero100Lower i : ℝ) + 1 / 100) := by
  have h : (74 : ℚ) / 125 < ∑ i : Fin 29, 1 / (lowZero100Lower i + 1 / 100) := by decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr h

/-- For positive ordinates below the 29 upper endpoints, the reciprocal
sum exceeds 0.592. Termwise comparison gives the coefficient for the
disjoint intervals in the low-height lower bound. -/
theorem lowZero100_reciprocal_gt {g : Fin 29 → ℝ} (hp : ∀ i, 0 < g i)
    (hu : LowZero100UpperBounds g) : 74 / 125 < ∑ i, 1 / g i := by
  apply lt_of_lt_of_le upper_reciprocal
  exact Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (hp i) (hu i)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
