/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCache
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Shared residual powers on the fourth grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Compute one candidate table for all positive blocks from the initial residuals.
The kernel compares the complete table with the starting rows. -/
private def fourthPowers : List (List (List ℤ)) :=
  eval% fourthState0.powers

/-- Check all powers against the starting state. This private equality suffices
for runs of any length because rotations preserve the residuals. -/
private theorem fourth_powers_eq : fourthPowers = fourthState0.powers := by
  apply eq_of_beq
  decide +kernel

/-- The next k checks on the fourth grid from s use the same initial powers. -/
@[expose]
def FourthGridTail (s : RotationState) (k : ℕ) : Prop :=
  PowerTail s fourthState0.powers fourthBinPlan.padding 20400 905 k

/-- Test j rotations starting at s and compare the updated rows with u.
Keep the candidate powers internal to the check. -/
def fourthRun (u s : RotationState) (j : ℕ) : Bool :=
  RotationState.reducedRun u fourthPowers fourthBinPlan.padding 20400 905 j s

/-- A successful run from s to u extends a suffix of length k at u.
Replace the candidate powers by the checked table, then prepend all j steps. -/
theorem fourth_run_tail {s u : RotationState} {k j : ℕ} (h : fourthRun u s j = true)
    (ht : FourthGridTail u k) : FourthGridTail s (k + j) := by
  rw [fourthRun, fourth_powers_eq] at h
  exact reduced_run_tail h ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
