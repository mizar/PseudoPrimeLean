/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries442
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries442
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries430
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 431 through 442 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 431 through 434 to a verified suffix at state 434.
The kernel checks each block and the final record equality. -/
theorem second_extend_434 {k : ℕ} (h : SecondGridTail secondState434 k) :
    SecondGridTail secondState430 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 435 through 438 to a verified suffix at state 438.
The kernel checks each block and the final record equality. -/
theorem second_extend_438 {k : ℕ} (h : SecondGridTail secondState438 k) :
    SecondGridTail secondState434 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 439 through 442 to a verified suffix at state 442.
The kernel checks each block and the final record equality. -/
theorem second_extend_442 {k : ℕ} (h : SecondGridTail secondState442 k) :
    SecondGridTail secondState438 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
