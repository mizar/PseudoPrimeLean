/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries154
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries154
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries142
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 143 through 154 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 143 through 146 to a verified suffix at state 146.
The kernel checks each block and the final record equality. -/
theorem second_extend_146 {k : ℕ} (h : SecondGridTail secondState146 k) :
    SecondGridTail secondState142 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 147 through 150 to a verified suffix at state 150.
The kernel checks each block and the final record equality. -/
theorem second_extend_150 {k : ℕ} (h : SecondGridTail secondState150 k) :
    SecondGridTail secondState146 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 151 through 154 to a verified suffix at state 154.
The kernel checks each block and the final record equality. -/
theorem second_extend_154 {k : ℕ} (h : SecondGridTail secondState154 k) :
    SecondGridTail secondState150 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
