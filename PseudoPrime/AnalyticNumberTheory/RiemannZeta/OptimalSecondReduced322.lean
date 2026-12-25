/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries322
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries322
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries310
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 311 through 322 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 311 through 314 to a verified suffix at state 314.
The kernel checks each block and the final record equality. -/
theorem second_extend_314 {k : ℕ} (h : SecondGridTail secondState314 k) :
    SecondGridTail secondState310 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 315 through 318 to a verified suffix at state 318.
The kernel checks each block and the final record equality. -/
theorem second_extend_318 {k : ℕ} (h : SecondGridTail secondState318 k) :
    SecondGridTail secondState314 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 319 through 322 to a verified suffix at state 322.
The kernel checks each block and the final record equality. -/
theorem second_extend_322 {k : ℕ} (h : SecondGridTail secondState322 k) :
    SecondGridTail secondState318 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
