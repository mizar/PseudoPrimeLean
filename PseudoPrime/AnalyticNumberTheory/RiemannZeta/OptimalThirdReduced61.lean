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

/-! # Third grid checks for rotations 47 through 61 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 47 through 51 to a verified suffix at state 51.
The kernel checks each block and the final record equality. -/
theorem third_extend_51 {k : ℕ} (h : ThirdGridTail thirdState51 k) :
    ThirdGridTail thirdState46 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 52 through 56 to a verified suffix at state 56.
The kernel checks each block and the final record equality. -/
theorem third_extend_56 {k : ℕ} (h : ThirdGridTail thirdState56 k) :
    ThirdGridTail thirdState51 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 57 through 61 to a verified suffix at state 61.
The kernel checks each block and the final record equality. -/
theorem third_extend_61 {k : ℕ} (h : ThirdGridTail thirdState61 k) :
    ThirdGridTail thirdState56 (k + 5) := by
  refine third_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
