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

/-! # Third grid checks for rotations 227 through 241 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 227 through 231 to a verified suffix at state 231.
The kernel checks each block and the final record equality. -/
theorem third_extend_231 {k : ℕ} (h : ThirdGridTail thirdState231 k) :
    ThirdGridTail thirdState226 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 232 through 236 to a verified suffix at state 236.
The kernel checks each block and the final record equality. -/
theorem third_extend_236 {k : ℕ} (h : ThirdGridTail thirdState236 k) :
    ThirdGridTail thirdState231 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 237 through 241 to a verified suffix at state 241.
The kernel checks each block and the final record equality. -/
theorem third_extend_241 {k : ℕ} (h : ThirdGridTail thirdState241 k) :
    ThirdGridTail thirdState236 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
