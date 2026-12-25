/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries214
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries214
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries202
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 203 through 214 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 203 through 206 to a verified suffix at state 206.
The kernel checks each block and the final record equality. -/
theorem second_extend_206 {k : ℕ} (h : SecondGridTail secondState206 k) :
    SecondGridTail secondState202 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 207 through 210 to a verified suffix at state 210.
The kernel checks each block and the final record equality. -/
theorem second_extend_210 {k : ℕ} (h : SecondGridTail secondState210 k) :
    SecondGridTail secondState206 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 211 through 214 to a verified suffix at state 214.
The kernel checks each block and the final record equality. -/
theorem second_extend_214 {k : ℕ} (h : SecondGridTail secondState214 k) :
    SecondGridTail secondState210 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
