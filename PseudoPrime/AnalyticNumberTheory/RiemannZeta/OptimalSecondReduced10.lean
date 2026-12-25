/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries10
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries10
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondState
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 1 through 10 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 1 through 4 to a verified suffix at state 4.
The kernel checks each block and the final record equality. -/
theorem second_extend_4 {k : ℕ} (h : SecondGridTail secondState4 k) :
    SecondGridTail secondState0 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 5 through 8 to a verified suffix at state 8.
The kernel checks each block and the final record equality. -/
theorem second_extend_8 {k : ℕ} (h : SecondGridTail secondState8 k) :
    SecondGridTail secondState4 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 9 through 10 to a verified suffix at state 10.
The kernel checks each block and the final record equality. -/
theorem second_extend_10 {k : ℕ} (h : SecondGridTail secondState10 k) :
    SecondGridTail secondState8 (k + 2) := by
  refine second_run_tail (j := 2) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
