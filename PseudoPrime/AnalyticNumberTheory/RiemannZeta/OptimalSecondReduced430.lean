/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries430
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries430
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries418
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 419 through 430 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 419 through 422 to a verified suffix at state 422.
The kernel checks each block and the final record equality. -/
theorem second_extend_422 {k : ℕ} (h : SecondGridTail secondState422 k) :
    SecondGridTail secondState418 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 423 through 426 to a verified suffix at state 426.
The kernel checks each block and the final record equality. -/
theorem second_extend_426 {k : ℕ} (h : SecondGridTail secondState426 k) :
    SecondGridTail secondState422 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 427 through 430 to a verified suffix at state 430.
The kernel checks each block and the final record equality. -/
theorem second_extend_430 {k : ℕ} (h : SecondGridTail secondState430 k) :
    SecondGridTail secondState426 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
