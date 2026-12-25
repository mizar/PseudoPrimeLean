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

/-! # Third grid checks for rotations 152 through 166 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 152 through 156 to a verified suffix at state 156.
The kernel checks each block and the final record equality. -/
theorem third_extend_156 {k : ℕ} (h : ThirdGridTail thirdState156 k) :
    ThirdGridTail thirdState151 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 157 through 161 to a verified suffix at state 161.
The kernel checks each block and the final record equality. -/
theorem third_extend_161 {k : ℕ} (h : ThirdGridTail thirdState161 k) :
    ThirdGridTail thirdState156 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 162 through 166 to a verified suffix at state 166.
The kernel checks each block and the final record equality. -/
theorem third_extend_166 {k : ℕ} (h : ThirdGridTail thirdState166 k) :
    ThirdGridTail thirdState161 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
