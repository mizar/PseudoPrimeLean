/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries241
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries181
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 182 through 196 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 182 through 186 to a verified suffix at state 186.
The kernel checks each block and the final record equality. -/
theorem third_extend_186 {k : ℕ} (h : ThirdGridTail thirdState186 k) :
    ThirdGridTail thirdState181 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 187 through 191 to a verified suffix at state 191.
The kernel checks each block and the final record equality. -/
theorem third_extend_191 {k : ℕ} (h : ThirdGridTail thirdState191 k) :
    ThirdGridTail thirdState186 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 192 through 196 to a verified suffix at state 196.
The kernel checks each block and the final record equality. -/
theorem third_extend_196 {k : ℕ} (h : ThirdGridTail thirdState196 k) :
    ThirdGridTail thirdState191 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
