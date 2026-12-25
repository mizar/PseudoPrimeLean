/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCache
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Shared residual powers on the first grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the quoted rows before checking the full table.
set_option Elab.async false

/-- Residual powers for the two rows beginning at row 0. -/
private def powers0 : List (List (List ℤ)) :=
  eval% firstSlice0.powers

/-- Residual powers for the two rows beginning at row 2. -/
private def powers2 : List (List (List ℤ)) :=
  eval% firstSlice2.powers

/-- Residual powers for the two rows beginning at row 4. -/
private def powers4 : List (List (List ℤ)) :=
  eval% firstSlice4.powers

/-- Residual powers for the two rows beginning at row 6. -/
private def powers6 : List (List (List ℤ)) :=
  eval% firstSlice6.powers

/-- Residual powers for the two rows beginning at row 8. -/
private def powers8 : List (List (List ℤ)) :=
  eval% firstSlice8.powers

/-- Residual powers for the two rows beginning at row 10. -/
private def powers10 : List (List (List ℤ)) :=
  eval% firstSlice10.powers

/-- Residual powers for the two rows beginning at row 12. -/
private def powers12 : List (List (List ℤ)) :=
  eval% firstSlice12.powers

/-- Residual powers for the two rows beginning at row 14. -/
private def powers14 : List (List (List ℤ)) :=
  eval% firstSlice14.powers

/-- Residual powers for the two rows beginning at row 16. -/
private def powers16 : List (List (List ℤ)) :=
  eval% firstSlice16.powers

/-- Residual powers for the two rows beginning at row 18. -/
private def powers18 : List (List (List ℤ)) :=
  eval% firstSlice18.powers

/-- Residual powers for the two rows beginning at row 20. -/
private def powers20 : List (List (List ℤ)) :=
  eval% firstSlice20.powers

/-- Residual powers for the two rows beginning at row 22. -/
private def powers22 : List (List (List ℤ)) :=
  eval% firstSlice22.powers

/-- Residual powers for the two rows beginning at row 24. -/
private def powers24 : List (List (List ℤ)) :=
  eval% firstSlice24.powers

/-- Residual powers for the two rows beginning at row 26. -/
private def powers26 : List (List (List ℤ)) :=
  eval% firstSlice26.powers

/-- Residual powers for the two rows beginning at row 28. -/
private def powers28 : List (List (List ℤ)) :=
  eval% firstSlice28.powers

/-- Residual powers for the two rows beginning at row 30. -/
private def powers30 : List (List (List ℤ)) :=
  eval% firstSlice30.powers

/-- Residual powers for the final group beginning at row 32. -/
private def powers32 : List (List (List ℤ)) :=
  eval% firstSlice32.powers

/-- Join the candidate rows in the order of the initial state. -/
private def firstPowers : List (List (List ℤ)) :=
  powers0 ++ powers2 ++ powers4 ++ powers6 ++ powers8 ++ powers10 ++ powers12 ++ powers14 ++
    powers16 ++
    powers18 ++
    powers20 ++
    powers22 ++
    powers24 ++
    powers26 ++
    powers28 ++
    powers30 ++
    powers32

/-- Check all powers against the starting state. This private equality suffices
for runs of any length because rotations preserve the residuals. -/
private theorem first_powers_eq : firstPowers = firstState0.powers := by
  apply eq_of_beq
  decide +kernel

/-- The next k checks on the first grid from s use the same initial powers. -/
@[expose]
def FirstGridTail (s : RotationState) (k : ℕ) : Prop :=
  PowerTail s firstState0.powers firstBinPlan.padding 20600 899 k

/-- Test j rotations starting at s and compare the updated rows with u.
Keep the candidate powers internal to the check. -/
def firstRun (u s : RotationState) (j : ℕ) : Bool :=
  RotationState.reducedRun u firstPowers firstBinPlan.padding 20600 899 j s

/-- A successful run from s to u extends a suffix of length k at u.
Replace the candidate powers by the checked table, then prepend all j steps. -/
theorem first_run_tail {s u : RotationState} {k j : ℕ} (h : firstRun u s j = true)
    (ht : FirstGridTail u k) : FirstGridTail s (k + j) := by
  rw [firstRun, first_powers_eq] at h
  exact reduced_run_tail h ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
