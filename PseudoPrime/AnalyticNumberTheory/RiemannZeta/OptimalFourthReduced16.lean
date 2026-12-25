/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Fourth grid checks for rotations 1 through 16 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 1 through 6 to a verified suffix at state 6.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_6 {k : ℕ} (h : FourthGridTail fourthState6 k) :
    FourthGridTail fourthState0 (k + 6) := by
  refine fourth_run_tail (j := 6) ?_ h
  decide +kernel

/-- Prepend rotations 7 through 11 to a verified suffix at state 11.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_11 {k : ℕ} (h : FourthGridTail fourthState11 k) :
    FourthGridTail fourthState6 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 12 through 16 to a verified suffix at state 16.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_16 {k : ℕ} (h : FourthGridTail fourthState16 k) :
    FourthGridTail fourthState11 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
