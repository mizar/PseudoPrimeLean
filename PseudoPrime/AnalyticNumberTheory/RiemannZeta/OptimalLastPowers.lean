/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastState
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCache
import Mathlib.Tactic.Eval

/-! # Shared residual powers on the last grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Compute one candidate table for all positive blocks from the initial residuals.
The kernel compares the complete table with the starting rows. -/
private def lastPowers : List (List (List ℤ)) :=
  eval% lastState0.powers

/-- Check all powers against the starting state. This private equality suffices
for runs of any length because rotations preserve the residuals. -/
private theorem last_powers_eq : lastPowers = lastState0.powers := by
  apply eq_of_beq
  decide +kernel

/-- The next k checks on the last grid from s use the same initial powers. -/
@[expose]
def LastGridTail (s : RotationState) (k : ℕ) : Prop :=
  PowerTail s lastState0.powers lastBinPlan.padding 19600 938 k

/-- Test j rotations starting at s and compare the updated rows with u.
Keep the candidate powers internal to the check. -/
def lastRun (u s : RotationState) (j : ℕ) : Bool :=
  RotationState.reducedRun u lastPowers lastBinPlan.padding 19600 938 j s

/-- A successful run from s to u extends a suffix of length k at u.
Replace the candidate powers by the checked table, then prepend all j steps. -/
theorem last_run_tail {s u : RotationState} {k j : ℕ} (h : lastRun u s j = true)
    (ht : LastGridTail u k) : LastGridTail s (k + j) := by
  rw [lastRun, last_powers_eq] at h
  exact reduced_run_tail h ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
