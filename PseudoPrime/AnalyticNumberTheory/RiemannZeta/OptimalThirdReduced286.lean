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

/-! # Third grid checks for rotations 272 through 286 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 272 through 276 to a verified suffix at state 276.
The kernel checks each block and the final record equality. -/
theorem third_extend_276 {k : ℕ} (h : ThirdGridTail thirdState276 k) :
    ThirdGridTail thirdState271 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 277 through 281 to a verified suffix at state 281.
The kernel checks each block and the final record equality. -/
theorem third_extend_281 {k : ℕ} (h : ThirdGridTail thirdState281 k) :
    ThirdGridTail thirdState276 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 282 through 286 to a verified suffix at state 286.
The kernel checks each block and the final record equality. -/
theorem third_extend_286 {k : ℕ} (h : ThirdGridTail thirdState286 k) :
    ThirdGridTail thirdState281 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
