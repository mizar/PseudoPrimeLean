/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries301
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries301
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 287 through 301 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 287 through 291 to a verified suffix at state 291.
The kernel checks each block and the final record equality. -/
theorem third_extend_291 {k : ℕ} (h : ThirdGridTail thirdState291 k) :
    ThirdGridTail thirdState286 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 292 through 296 to a verified suffix at state 296.
The kernel checks each block and the final record equality. -/
theorem third_extend_296 {k : ℕ} (h : ThirdGridTail thirdState296 k) :
    ThirdGridTail thirdState291 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 297 through 301 to a verified suffix at state 301.
The kernel checks each block and the final record equality. -/
theorem third_extend_301 {k : ℕ} (h : ThirdGridTail thirdState301 k) :
    ThirdGridTail thirdState296 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
