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
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Fourth grid checks for rotations 87 through 101 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 87 through 91 to a verified suffix at state 91.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_91 {k : ℕ} (h : FourthGridTail fourthState91 k) :
    FourthGridTail fourthState86 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 92 through 96 to a verified suffix at state 96.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_96 {k : ℕ} (h : FourthGridTail fourthState96 k) :
    FourthGridTail fourthState91 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 97 through 101 to a verified suffix at state 101.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_101 {k : ℕ} (h : FourthGridTail fourthState101 k) :
    FourthGridTail fourthState96 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
