/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries111
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries111
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Fourth grid checks for rotations 57 through 71 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 57 through 61 to a verified suffix at state 61.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_61 {k : ℕ} (h : FourthGridTail fourthState61 k) :
    FourthGridTail fourthState56 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 62 through 66 to a verified suffix at state 66.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_66 {k : ℕ} (h : FourthGridTail fourthState66 k) :
    FourthGridTail fourthState61 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 67 through 71 to a verified suffix at state 71.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_71 {k : ℕ} (h : FourthGridTail fourthState71 k) :
    FourthGridTail fourthState66 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
