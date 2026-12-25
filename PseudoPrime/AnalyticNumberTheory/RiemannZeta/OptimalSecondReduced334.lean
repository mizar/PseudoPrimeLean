/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries334
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries334
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries322
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 323 through 334 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 323 through 326 to a verified suffix at state 326.
The kernel checks each block and the final record equality. -/
theorem second_extend_326 {k : ℕ} (h : SecondGridTail secondState326 k) :
    SecondGridTail secondState322 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 327 through 330 to a verified suffix at state 330.
The kernel checks each block and the final record equality. -/
theorem second_extend_330 {k : ℕ} (h : SecondGridTail secondState330 k) :
    SecondGridTail secondState326 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 331 through 334 to a verified suffix at state 334.
The kernel checks each block and the final record equality. -/
theorem second_extend_334 {k : ℕ} (h : SecondGridTail secondState334 k) :
    SecondGridTail secondState330 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
