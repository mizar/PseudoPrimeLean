/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries166
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries166
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries154
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 155 through 166 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 155 through 158 to a verified suffix at state 158.
The kernel checks each block and the final record equality. -/
theorem second_extend_158 {k : ℕ} (h : SecondGridTail secondState158 k) :
    SecondGridTail secondState154 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 159 through 162 to a verified suffix at state 162.
The kernel checks each block and the final record equality. -/
theorem second_extend_162 {k : ℕ} (h : SecondGridTail secondState162 k) :
    SecondGridTail secondState158 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 163 through 166 to a verified suffix at state 166.
The kernel checks each block and the final record equality. -/
theorem second_extend_166 {k : ℕ} (h : SecondGridTail secondState166 k) :
    SecondGridTail secondState162 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
