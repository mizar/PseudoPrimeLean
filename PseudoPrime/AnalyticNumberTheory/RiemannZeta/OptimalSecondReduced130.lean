/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries130
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries130
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries118
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 119 through 130 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 119 through 122 to a verified suffix at state 122.
The kernel checks each block and the final record equality. -/
theorem second_extend_122 {k : ℕ} (h : SecondGridTail secondState122 k) :
    SecondGridTail secondState118 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 123 through 126 to a verified suffix at state 126.
The kernel checks each block and the final record equality. -/
theorem second_extend_126 {k : ℕ} (h : SecondGridTail secondState126 k) :
    SecondGridTail secondState122 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 127 through 130 to a verified suffix at state 130.
The kernel checks each block and the final record equality. -/
theorem second_extend_130 {k : ℕ} (h : SecondGridTail secondState130 k) :
    SecondGridTail secondState126 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
