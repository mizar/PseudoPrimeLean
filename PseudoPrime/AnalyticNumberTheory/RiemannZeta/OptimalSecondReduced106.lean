/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries106
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries106
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries94
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 95 through 106 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 95 through 98 to a verified suffix at state 98.
The kernel checks each block and the final record equality. -/
theorem second_extend_98 {k : ℕ} (h : SecondGridTail secondState98 k) :
    SecondGridTail secondState94 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 99 through 102 to a verified suffix at state 102.
The kernel checks each block and the final record equality. -/
theorem second_extend_102 {k : ℕ} (h : SecondGridTail secondState102 k) :
    SecondGridTail secondState98 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 103 through 106 to a verified suffix at state 106.
The kernel checks each block and the final record equality. -/
theorem second_extend_106 {k : ℕ} (h : SecondGridTail secondState106 k) :
    SecondGridTail secondState102 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
