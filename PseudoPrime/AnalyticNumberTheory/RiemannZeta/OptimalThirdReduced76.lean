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
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBoundaries61
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Third grid checks for rotations 62 through 76 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 62 through 66 to a verified suffix at state 66.
The kernel checks each block and the final record equality. -/
theorem third_extend_66 {k : ℕ} (h : ThirdGridTail thirdState66 k) :
    ThirdGridTail thirdState61 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 67 through 71 to a verified suffix at state 71.
The kernel checks each block and the final record equality. -/
theorem third_extend_71 {k : ℕ} (h : ThirdGridTail thirdState71 k) :
    ThirdGridTail thirdState66 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 72 through 76 to a verified suffix at state 76.
The kernel checks each block and the final record equality. -/
theorem third_extend_76 {k : ℕ} (h : ThirdGridTail thirdState76 k) :
    ThirdGridTail thirdState71 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
