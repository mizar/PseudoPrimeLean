/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries118
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries118
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries106
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 107 through 118 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 107 through 110 to a verified suffix at state 110.
The kernel checks each block and the final record equality. -/
theorem second_extend_110 {k : ℕ} (h : SecondGridTail secondState110 k) :
    SecondGridTail secondState106 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 111 through 114 to a verified suffix at state 114.
The kernel checks each block and the final record equality. -/
theorem second_extend_114 {k : ℕ} (h : SecondGridTail secondState114 k) :
    SecondGridTail secondState110 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 115 through 118 to a verified suffix at state 118.
The kernel checks each block and the final record equality. -/
theorem second_extend_118 {k : ℕ} (h : SecondGridTail secondState118 k) :
    SecondGridTail secondState114 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
