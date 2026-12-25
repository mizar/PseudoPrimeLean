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

/-! # Third grid checks for rotations 332 through 346 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 332 through 336 to a verified suffix at state 336.
The kernel checks each block and the final record equality. -/
theorem third_extend_336 {k : ℕ} (h : ThirdGridTail thirdState336 k) :
    ThirdGridTail thirdState331 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 337 through 341 to a verified suffix at state 341.
The kernel checks each block and the final record equality. -/
theorem third_extend_341 {k : ℕ} (h : ThirdGridTail thirdState341 k) :
    ThirdGridTail thirdState336 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 342 through 346 to a verified suffix at state 346.
The kernel checks each block and the final record equality. -/
theorem third_extend_346 {k : ℕ} (h : ThirdGridTail thirdState346 k) :
    ThirdGridTail thirdState341 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
