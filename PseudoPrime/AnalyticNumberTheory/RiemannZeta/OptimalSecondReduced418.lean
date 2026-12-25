/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries418
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries418
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries406
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 407 through 418 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 407 through 410 to a verified suffix at state 410.
The kernel checks each block and the final record equality. -/
theorem second_extend_410 {k : ℕ} (h : SecondGridTail secondState410 k) :
    SecondGridTail secondState406 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 411 through 414 to a verified suffix at state 414.
The kernel checks each block and the final record equality. -/
theorem second_extend_414 {k : ℕ} (h : SecondGridTail secondState414 k) :
    SecondGridTail secondState410 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 415 through 418 to a verified suffix at state 418.
The kernel checks each block and the final record equality. -/
theorem second_extend_418 {k : ℕ} (h : SecondGridTail secondState418 k) :
    SecondGridTail secondState414 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
