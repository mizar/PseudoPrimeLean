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
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Fourth grid checks for rotations 17 through 31 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 17 through 21 to a verified suffix at state 21.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_21 {k : ℕ} (h : FourthGridTail fourthState21 k) :
    FourthGridTail fourthState16 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 22 through 26 to a verified suffix at state 26.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_26 {k : ℕ} (h : FourthGridTail fourthState26 k) :
    FourthGridTail fourthState21 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 27 through 31 to a verified suffix at state 31.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_31 {k : ℕ} (h : FourthGridTail fourthState31 k) :
    FourthGridTail fourthState26 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
