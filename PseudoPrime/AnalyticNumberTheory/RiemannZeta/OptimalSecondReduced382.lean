/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries382
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries382
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries370
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 371 through 382 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 371 through 374 to a verified suffix at state 374.
The kernel checks each block and the final record equality. -/
theorem second_extend_374 {k : ℕ} (h : SecondGridTail secondState374 k) :
    SecondGridTail secondState370 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 375 through 378 to a verified suffix at state 378.
The kernel checks each block and the final record equality. -/
theorem second_extend_378 {k : ℕ} (h : SecondGridTail secondState378 k) :
    SecondGridTail secondState374 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 379 through 382 to a verified suffix at state 382.
The kernel checks each block and the final record equality. -/
theorem second_extend_382 {k : ℕ} (h : SecondGridTail secondState382 k) :
    SecondGridTail secondState378 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
