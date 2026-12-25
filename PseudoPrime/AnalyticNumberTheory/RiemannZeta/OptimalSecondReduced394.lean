/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries394
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries394
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries382
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 383 through 394 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 383 through 386 to a verified suffix at state 386.
The kernel checks each block and the final record equality. -/
theorem second_extend_386 {k : ℕ} (h : SecondGridTail secondState386 k) :
    SecondGridTail secondState382 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 387 through 390 to a verified suffix at state 390.
The kernel checks each block and the final record equality. -/
theorem second_extend_390 {k : ℕ} (h : SecondGridTail secondState390 k) :
    SecondGridTail secondState386 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 391 through 394 to a verified suffix at state 394.
The kernel checks each block and the final record equality. -/
theorem second_extend_394 {k : ℕ} (h : SecondGridTail secondState394 k) :
    SecondGridTail secondState390 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
