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

/-! # Third grid checks for rotations 167 through 181 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 167 through 171 to a verified suffix at state 171.
The kernel checks each block and the final record equality. -/
theorem third_extend_171 {k : ℕ} (h : ThirdGridTail thirdState171 k) :
    ThirdGridTail thirdState166 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 172 through 176 to a verified suffix at state 176.
The kernel checks each block and the final record equality. -/
theorem third_extend_176 {k : ℕ} (h : ThirdGridTail thirdState176 k) :
    ThirdGridTail thirdState171 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 177 through 181 to a verified suffix at state 181.
The kernel checks each block and the final record equality. -/
theorem third_extend_181 {k : ℕ} (h : ThirdGridTail thirdState181 k) :
    ThirdGridTail thirdState176 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
