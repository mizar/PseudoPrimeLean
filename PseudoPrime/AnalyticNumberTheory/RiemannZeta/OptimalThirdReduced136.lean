/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries181
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries181
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries121
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 122 through 136 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 122 through 126 to a verified suffix at state 126.
The kernel checks each block and the final record equality. -/
theorem third_extend_126 {k : ℕ} (h : ThirdGridTail thirdState126 k) :
    ThirdGridTail thirdState121 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 127 through 131 to a verified suffix at state 131.
The kernel checks each block and the final record equality. -/
theorem third_extend_131 {k : ℕ} (h : ThirdGridTail thirdState131 k) :
    ThirdGridTail thirdState126 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 132 through 136 to a verified suffix at state 136.
The kernel checks each block and the final record equality. -/
theorem third_extend_136 {k : ℕ} (h : ThirdGridTail thirdState136 k) :
    ThirdGridTail thirdState131 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
