/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # First grid checks for rotations 1 through 16 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 1 through 6 to a verified suffix at state 6.
The kernel checks each block and the final record equality. -/
theorem first_extend_6 {k : ℕ} (h : FirstGridTail firstState6 k) :
    FirstGridTail firstState0 (k + 6) := by
  refine first_run_tail (j := 6) ?_ h
  decide +kernel

/-- Prepend rotations 7 through 11 to a verified suffix at state 11.
The kernel checks each block and the final record equality. -/
theorem first_extend_11 {k : ℕ} (h : FirstGridTail firstState11 k) :
    FirstGridTail firstState6 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 12 through 16 to a verified suffix at state 16.
The kernel checks each block and the final record equality. -/
theorem first_extend_16 {k : ℕ} (h : FirstGridTail firstState16 k) :
    FirstGridTail firstState11 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
