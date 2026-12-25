/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries190
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries190
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries178
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 179 through 190 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 179 through 182 to a verified suffix at state 182.
The kernel checks each block and the final record equality. -/
theorem second_extend_182 {k : ℕ} (h : SecondGridTail secondState182 k) :
    SecondGridTail secondState178 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 183 through 186 to a verified suffix at state 186.
The kernel checks each block and the final record equality. -/
theorem second_extend_186 {k : ℕ} (h : SecondGridTail secondState186 k) :
    SecondGridTail secondState182 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 187 through 190 to a verified suffix at state 190.
The kernel checks each block and the final record equality. -/
theorem second_extend_190 {k : ℕ} (h : SecondGridTail secondState190 k) :
    SecondGridTail secondState186 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
