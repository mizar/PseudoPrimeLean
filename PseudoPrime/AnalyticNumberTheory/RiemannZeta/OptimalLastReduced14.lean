/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBoundaries63
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBoundaries63
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Last grid checks for rotations 1 through 14 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 1 through 5 to a verified suffix at state 5.
The kernel checks each block and the final record equality. -/
theorem last_extend_5 {k : ℕ} (h : LastGridTail lastState5 k) :
    LastGridTail lastState0 (k + 5) := by
  refine last_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 6 through 10 to a verified suffix at state 10.
The kernel checks each block and the final record equality. -/
theorem last_extend_10 {k : ℕ} (h : LastGridTail lastState10 k) :
    LastGridTail lastState5 (k + 5) := by
  refine last_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 11 through 14 to a verified suffix at state 14.
The kernel checks each block and the final record equality. -/
theorem last_extend_14 {k : ℕ} (h : LastGridTail lastState14 k) :
    LastGridTail lastState10 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
