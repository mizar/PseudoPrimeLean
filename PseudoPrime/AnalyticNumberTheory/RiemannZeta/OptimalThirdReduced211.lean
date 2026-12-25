/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 197 through 211 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 197 through 201 to a verified suffix at state 201.
The kernel checks each block and the final record equality. -/
theorem third_extend_201 {k : ℕ} (h : ThirdGridTail thirdState201 k) :
    ThirdGridTail thirdState196 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 202 through 206 to a verified suffix at state 206.
The kernel checks each block and the final record equality. -/
theorem third_extend_206 {k : ℕ} (h : ThirdGridTail thirdState206 k) :
    ThirdGridTail thirdState201 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 207 through 211 to a verified suffix at state 211.
The kernel checks each block and the final record equality. -/
theorem third_extend_211 {k : ℕ} (h : ThirdGridTail thirdState211 k) :
    ThirdGridTail thirdState206 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
