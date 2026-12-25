/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries370
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries370
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries358
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 359 through 370 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 359 through 362 to a verified suffix at state 362.
The kernel checks each block and the final record equality. -/
theorem second_extend_362 {k : ℕ} (h : SecondGridTail secondState362 k) :
    SecondGridTail secondState358 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 363 through 366 to a verified suffix at state 366.
The kernel checks each block and the final record equality. -/
theorem second_extend_366 {k : ℕ} (h : SecondGridTail secondState366 k) :
    SecondGridTail secondState362 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 367 through 370 to a verified suffix at state 370.
The kernel checks each block and the final record equality. -/
theorem second_extend_370 {k : ℕ} (h : SecondGridTail secondState370 k) :
    SecondGridTail secondState366 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
