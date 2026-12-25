/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries406
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries406
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries394
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 395 through 406 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 395 through 398 to a verified suffix at state 398.
The kernel checks each block and the final record equality. -/
theorem second_extend_398 {k : ℕ} (h : SecondGridTail secondState398 k) :
    SecondGridTail secondState394 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 399 through 402 to a verified suffix at state 402.
The kernel checks each block and the final record equality. -/
theorem second_extend_402 {k : ℕ} (h : SecondGridTail secondState402 k) :
    SecondGridTail secondState398 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 403 through 406 to a verified suffix at state 406.
The kernel checks each block and the final record equality. -/
theorem second_extend_406 {k : ℕ} (h : SecondGridTail secondState406 k) :
    SecondGridTail secondState402 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
