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
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 242 through 256 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 242 through 246 to a verified suffix at state 246.
The kernel checks each block and the final record equality. -/
theorem third_extend_246 {k : ℕ} (h : ThirdGridTail thirdState246 k) :
    ThirdGridTail thirdState241 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 247 through 251 to a verified suffix at state 251.
The kernel checks each block and the final record equality. -/
theorem third_extend_251 {k : ℕ} (h : ThirdGridTail thirdState251 k) :
    ThirdGridTail thirdState246 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 252 through 256 to a verified suffix at state 256.
The kernel checks each block and the final record equality. -/
theorem third_extend_256 {k : ℕ} (h : ThirdGridTail thirdState256 k) :
    ThirdGridTail thirdState251 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
