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

/-! # Third grid checks for rotations 77 through 91 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 77 through 81 to a verified suffix at state 81.
The kernel checks each block and the final record equality. -/
theorem third_extend_81 {k : ℕ} (h : ThirdGridTail thirdState81 k) :
    ThirdGridTail thirdState76 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 82 through 86 to a verified suffix at state 86.
The kernel checks each block and the final record equality. -/
theorem third_extend_86 {k : ℕ} (h : ThirdGridTail thirdState86 k) :
    ThirdGridTail thirdState81 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 87 through 91 to a verified suffix at state 91.
The kernel checks each block and the final record equality. -/
theorem third_extend_91 {k : ℕ} (h : ThirdGridTail thirdState91 k) :
    ThirdGridTail thirdState86 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
