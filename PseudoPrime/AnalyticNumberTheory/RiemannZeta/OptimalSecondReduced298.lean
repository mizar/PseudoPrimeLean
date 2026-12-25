/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries298
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries298
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries286
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 287 through 298 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 287 through 290 to a verified suffix at state 290.
The kernel checks each block and the final record equality. -/
theorem second_extend_290 {k : ℕ} (h : SecondGridTail secondState290 k) :
    SecondGridTail secondState286 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 291 through 294 to a verified suffix at state 294.
The kernel checks each block and the final record equality. -/
theorem second_extend_294 {k : ℕ} (h : SecondGridTail secondState294 k) :
    SecondGridTail secondState290 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 295 through 298 to a verified suffix at state 298.
The kernel checks each block and the final record equality. -/
theorem second_extend_298 {k : ℕ} (h : SecondGridTail secondState298 k) :
    SecondGridTail secondState294 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
