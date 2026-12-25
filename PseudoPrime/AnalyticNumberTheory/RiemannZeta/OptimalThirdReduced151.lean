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
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 137 through 151 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 137 through 141 to a verified suffix at state 141.
The kernel checks each block and the final record equality. -/
theorem third_extend_141 {k : ℕ} (h : ThirdGridTail thirdState141 k) :
    ThirdGridTail thirdState136 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 142 through 146 to a verified suffix at state 146.
The kernel checks each block and the final record equality. -/
theorem third_extend_146 {k : ℕ} (h : ThirdGridTail thirdState146 k) :
    ThirdGridTail thirdState141 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 147 through 151 to a verified suffix at state 151.
The kernel checks each block and the final record equality. -/
theorem third_extend_151 {k : ℕ} (h : ThirdGridTail thirdState151 k) :
    ThirdGridTail thirdState146 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
