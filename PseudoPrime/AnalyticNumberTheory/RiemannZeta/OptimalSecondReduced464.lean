/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries464
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries464
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries454
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 455 through 464 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 455 through 458 to a verified suffix at state 458.
The kernel checks each block and the final record equality. -/
theorem second_extend_458 {k : ℕ} (h : SecondGridTail secondState458 k) :
    SecondGridTail secondState454 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 459 through 462 to a verified suffix at state 462.
The kernel checks each block and the final record equality. -/
theorem second_extend_462 {k : ℕ} (h : SecondGridTail secondState462 k) :
    SecondGridTail secondState458 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 463 through 464 to a verified suffix at state 464.
The kernel checks each block and the final record equality. -/
theorem second_extend_464 {k : ℕ} (h : SecondGridTail secondState464 k) :
    SecondGridTail secondState462 (k + 2) := by
  refine second_run_tail (j := 2) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
