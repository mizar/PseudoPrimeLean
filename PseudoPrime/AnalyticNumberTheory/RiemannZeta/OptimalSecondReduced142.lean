/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries142
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries142
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries130
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 131 through 142 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 131 through 134 to a verified suffix at state 134.
The kernel checks each block and the final record equality. -/
theorem second_extend_134 {k : ℕ} (h : SecondGridTail secondState134 k) :
    SecondGridTail secondState130 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 135 through 138 to a verified suffix at state 138.
The kernel checks each block and the final record equality. -/
theorem second_extend_138 {k : ℕ} (h : SecondGridTail secondState138 k) :
    SecondGridTail secondState134 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 139 through 142 to a verified suffix at state 142.
The kernel checks each block and the final record equality. -/
theorem second_extend_142 {k : ℕ} (h : SecondGridTail secondState142 k) :
    SecondGridTail secondState138 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
