/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries346
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries346
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries334
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 335 through 346 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 335 through 338 to a verified suffix at state 338.
The kernel checks each block and the final record equality. -/
theorem second_extend_338 {k : ℕ} (h : SecondGridTail secondState338 k) :
    SecondGridTail secondState334 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 339 through 342 to a verified suffix at state 342.
The kernel checks each block and the final record equality. -/
theorem second_extend_342 {k : ℕ} (h : SecondGridTail secondState342 k) :
    SecondGridTail secondState338 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 343 through 346 to a verified suffix at state 346.
The kernel checks each block and the final record equality. -/
theorem second_extend_346 {k : ℕ} (h : SecondGridTail secondState346 k) :
    SecondGridTail secondState342 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
