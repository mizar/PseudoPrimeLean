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

/-! # Third grid checks for rotations 92 through 106 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 92 through 96 to a verified suffix at state 96.
The kernel checks each block and the final record equality. -/
theorem third_extend_96 {k : ℕ} (h : ThirdGridTail thirdState96 k) :
    ThirdGridTail thirdState91 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 97 through 101 to a verified suffix at state 101.
The kernel checks each block and the final record equality. -/
theorem third_extend_101 {k : ℕ} (h : ThirdGridTail thirdState101 k) :
    ThirdGridTail thirdState96 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 102 through 106 to a verified suffix at state 106.
The kernel checks each block and the final record equality. -/
theorem third_extend_106 {k : ℕ} (h : ThirdGridTail thirdState106 k) :
    ThirdGridTail thirdState101 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
