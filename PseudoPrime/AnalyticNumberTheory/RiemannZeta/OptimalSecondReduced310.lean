/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries310
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries310
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries298
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 299 through 310 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 299 through 302 to a verified suffix at state 302.
The kernel checks each block and the final record equality. -/
theorem second_extend_302 {k : ℕ} (h : SecondGridTail secondState302 k) :
    SecondGridTail secondState298 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 303 through 306 to a verified suffix at state 306.
The kernel checks each block and the final record equality. -/
theorem second_extend_306 {k : ℕ} (h : SecondGridTail secondState306 k) :
    SecondGridTail secondState302 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 307 through 310 to a verified suffix at state 310.
The kernel checks each block and the final record equality. -/
theorem second_extend_310 {k : ℕ} (h : SecondGridTail secondState310 k) :
    SecondGridTail secondState306 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
