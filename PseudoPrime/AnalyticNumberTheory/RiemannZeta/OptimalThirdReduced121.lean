/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries121
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries121
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 107 through 121 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 107 through 111 to a verified suffix at state 111.
The kernel checks each block and the final record equality. -/
theorem third_extend_111 {k : ℕ} (h : ThirdGridTail thirdState111 k) :
    ThirdGridTail thirdState106 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 112 through 116 to a verified suffix at state 116.
The kernel checks each block and the final record equality. -/
theorem third_extend_116 {k : ℕ} (h : ThirdGridTail thirdState116 k) :
    ThirdGridTail thirdState111 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 117 through 121 to a verified suffix at state 121.
The kernel checks each block and the final record equality. -/
theorem third_extend_121 {k : ℕ} (h : ThirdGridTail thirdState121 k) :
    ThirdGridTail thirdState116 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
