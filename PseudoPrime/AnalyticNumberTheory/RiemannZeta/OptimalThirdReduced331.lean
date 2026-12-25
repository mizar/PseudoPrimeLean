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
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 317 through 331 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 317 through 321 to a verified suffix at state 321.
The kernel checks each block and the final record equality. -/
theorem third_extend_321 {k : ℕ} (h : ThirdGridTail thirdState321 k) :
    ThirdGridTail thirdState316 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 322 through 326 to a verified suffix at state 326.
The kernel checks each block and the final record equality. -/
theorem third_extend_326 {k : ℕ} (h : ThirdGridTail thirdState326 k) :
    ThirdGridTail thirdState321 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 327 through 331 to a verified suffix at state 331.
The kernel checks each block and the final record equality. -/
theorem third_extend_331 {k : ℕ} (h : ThirdGridTail thirdState331 k) :
    ThirdGridTail thirdState326 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
