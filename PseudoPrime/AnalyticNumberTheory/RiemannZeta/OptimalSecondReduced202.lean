/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries202
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries202
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries190
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 191 through 202 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 191 through 194 to a verified suffix at state 194.
The kernel checks each block and the final record equality. -/
theorem second_extend_194 {k : ℕ} (h : SecondGridTail secondState194 k) :
    SecondGridTail secondState190 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 195 through 198 to a verified suffix at state 198.
The kernel checks each block and the final record equality. -/
theorem second_extend_198 {k : ℕ} (h : SecondGridTail secondState198 k) :
    SecondGridTail secondState194 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 199 through 202 to a verified suffix at state 202.
The kernel checks each block and the final record equality. -/
theorem second_extend_202 {k : ℕ} (h : SecondGridTail secondState202 k) :
    SecondGridTail secondState198 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
