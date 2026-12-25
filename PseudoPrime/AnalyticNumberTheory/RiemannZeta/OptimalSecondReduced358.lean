/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries358
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries358
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries346
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 347 through 358 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 347 through 350 to a verified suffix at state 350.
The kernel checks each block and the final record equality. -/
theorem second_extend_350 {k : ℕ} (h : SecondGridTail secondState350 k) :
    SecondGridTail secondState346 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 351 through 354 to a verified suffix at state 354.
The kernel checks each block and the final record equality. -/
theorem second_extend_354 {k : ℕ} (h : SecondGridTail secondState354 k) :
    SecondGridTail secondState350 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 355 through 358 to a verified suffix at state 358.
The kernel checks each block and the final record equality. -/
theorem second_extend_358 {k : ℕ} (h : SecondGridTail secondState358 k) :
    SecondGridTail secondState354 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
