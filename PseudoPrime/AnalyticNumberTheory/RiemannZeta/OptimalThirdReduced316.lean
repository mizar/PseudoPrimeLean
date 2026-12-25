/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries346
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries346
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries301
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 302 through 316 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 302 through 306 to a verified suffix at state 306.
The kernel checks each block and the final record equality. -/
theorem third_extend_306 {k : ℕ} (h : ThirdGridTail thirdState306 k) :
    ThirdGridTail thirdState301 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 307 through 311 to a verified suffix at state 311.
The kernel checks each block and the final record equality. -/
theorem third_extend_311 {k : ℕ} (h : ThirdGridTail thirdState311 k) :
    ThirdGridTail thirdState306 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 312 through 316 to a verified suffix at state 316.
The kernel checks each block and the final record equality. -/
theorem third_extend_316 {k : ℕ} (h : ThirdGridTail thirdState316 k) :
    ThirdGridTail thirdState311 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
