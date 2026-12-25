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

/-! # Third grid checks for rotations 212 through 226 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 212 through 216 to a verified suffix at state 216.
The kernel checks each block and the final record equality. -/
theorem third_extend_216 {k : ℕ} (h : ThirdGridTail thirdState216 k) :
    ThirdGridTail thirdState211 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 217 through 221 to a verified suffix at state 221.
The kernel checks each block and the final record equality. -/
theorem third_extend_221 {k : ℕ} (h : ThirdGridTail thirdState221 k) :
    ThirdGridTail thirdState216 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 222 through 226 to a verified suffix at state 226.
The kernel checks each block and the final record equality. -/
theorem third_extend_226 {k : ℕ} (h : ThirdGridTail thirdState226 k) :
    ThirdGridTail thirdState221 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
