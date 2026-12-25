/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries61
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries61
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 17 through 31 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 17 through 21 to a verified suffix at state 21.
The kernel checks each block and the final record equality. -/
theorem third_extend_21 {k : ℕ} (h : ThirdGridTail thirdState21 k) :
    ThirdGridTail thirdState16 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 22 through 26 to a verified suffix at state 26.
The kernel checks each block and the final record equality. -/
theorem third_extend_26 {k : ℕ} (h : ThirdGridTail thirdState26 k) :
    ThirdGridTail thirdState21 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 27 through 31 to a verified suffix at state 31.
The kernel checks each block and the final record equality. -/
theorem third_extend_31 {k : ℕ} (h : ThirdGridTail thirdState31 k) :
    ThirdGridTail thirdState26 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
