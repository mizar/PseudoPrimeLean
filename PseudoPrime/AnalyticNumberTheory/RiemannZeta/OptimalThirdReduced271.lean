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

/-! # Third grid checks for rotations 257 through 271 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 257 through 261 to a verified suffix at state 261.
The kernel checks each block and the final record equality. -/
theorem third_extend_261 {k : ℕ} (h : ThirdGridTail thirdState261 k) :
    ThirdGridTail thirdState256 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 262 through 266 to a verified suffix at state 266.
The kernel checks each block and the final record equality. -/
theorem third_extend_266 {k : ℕ} (h : ThirdGridTail thirdState266 k) :
    ThirdGridTail thirdState261 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 267 through 271 to a verified suffix at state 271.
The kernel checks each block and the final record equality. -/
theorem third_extend_271 {k : ℕ} (h : ThirdGridTail thirdState271 k) :
    ThirdGridTail thirdState266 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
