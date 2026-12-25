/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCache
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Shared residual powers on the third grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the quoted rows before checking the full table.
set_option Elab.async false

/-- Residual powers for the two rows beginning at row 0. -/
private def powers0 : List (List (List ℤ)) :=
  eval% thirdSlice0.powers

/-- Residual powers for the two rows beginning at row 2. -/
private def powers2 : List (List (List ℤ)) :=
  eval% thirdSlice2.powers

/-- Residual powers for the two rows beginning at row 4. -/
private def powers4 : List (List (List ℤ)) :=
  eval% thirdSlice4.powers

/-- Residual powers for the two rows beginning at row 6. -/
private def powers6 : List (List (List ℤ)) :=
  eval% thirdSlice6.powers

/-- Residual powers for the two rows beginning at row 8. -/
private def powers8 : List (List (List ℤ)) :=
  eval% thirdSlice8.powers

/-- Residual powers for the two rows beginning at row 10. -/
private def powers10 : List (List (List ℤ)) :=
  eval% thirdSlice10.powers

/-- Residual powers for the two rows beginning at row 12. -/
private def powers12 : List (List (List ℤ)) :=
  eval% thirdSlice12.powers

/-- Residual powers for the two rows beginning at row 14. -/
private def powers14 : List (List (List ℤ)) :=
  eval% thirdSlice14.powers

/-- Residual powers for the two rows beginning at row 16. -/
private def powers16 : List (List (List ℤ)) :=
  eval% thirdSlice16.powers

/-- Residual powers for the two rows beginning at row 18. -/
private def powers18 : List (List (List ℤ)) :=
  eval% thirdSlice18.powers

/-- Residual powers for the two rows beginning at row 20. -/
private def powers20 : List (List (List ℤ)) :=
  eval% thirdSlice20.powers

/-- Residual powers for the two rows beginning at row 22. -/
private def powers22 : List (List (List ℤ)) :=
  eval% thirdSlice22.powers

/-- Residual powers for the two rows beginning at row 24. -/
private def powers24 : List (List (List ℤ)) :=
  eval% thirdSlice24.powers

/-- Residual powers for the two rows beginning at row 26. -/
private def powers26 : List (List (List ℤ)) :=
  eval% thirdSlice26.powers

/-- Residual powers for the final group beginning at row 28. -/
private def powers28 : List (List (List ℤ)) :=
  eval% thirdSlice28.powers

/-- Join the candidate rows in the order of the initial state. -/
private def thirdPowers : List (List (List ℤ)) :=
  powers0 ++ powers2 ++ powers4 ++ powers6 ++ powers8 ++ powers10 ++ powers12 ++ powers14 ++
    powers16 ++
    powers18 ++
    powers20 ++
    powers22 ++
    powers24 ++
    powers26 ++
    powers28

/-- Check all powers against the starting state. This private equality suffices
for runs of any length because rotations preserve the residuals. -/
private theorem third_powers_eq : thirdPowers = thirdState0.powers := by
  apply eq_of_beq
  decide +kernel

/-- The next k checks on the third grid from s use the same initial powers. -/
@[expose]
def ThirdGridTail (s : RotationState) (k : ℕ) : Prop :=
  PowerTail s thirdState0.powers thirdBinPlan.padding 18200 1003 k

/-- Test j rotations starting at s and compare the updated rows with u.
Keep the candidate powers internal to the check. -/
def thirdRun (u s : RotationState) (j : ℕ) : Bool :=
  RotationState.reducedRun u thirdPowers thirdBinPlan.padding 18200 1003 j s

/-- A successful run from s to u extends a suffix of length k at u.
Replace the candidate powers by the checked table, then prepend all j steps. -/
theorem third_run_tail {s u : RotationState} {k j : ℕ} (h : thirdRun u s j = true)
    (ht : ThirdGridTail u k) : ThirdGridTail s (k + j) := by
  rw [thirdRun, third_powers_eq] at h
  exact reduced_run_tail h ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
