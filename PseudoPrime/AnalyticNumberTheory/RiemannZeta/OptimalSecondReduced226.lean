/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries226
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries226
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries214
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 215 through 226 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 215 through 218 to a verified suffix at state 218.
The kernel checks each block and the final record equality. -/
theorem second_extend_218 {k : ℕ} (h : SecondGridTail secondState218 k) :
    SecondGridTail secondState214 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 219 through 222 to a verified suffix at state 222.
The kernel checks each block and the final record equality. -/
theorem second_extend_222 {k : ℕ} (h : SecondGridTail secondState222 k) :
    SecondGridTail secondState218 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 223 through 226 to a verified suffix at state 226.
The kernel checks each block and the final record equality. -/
theorem second_extend_226 {k : ℕ} (h : SecondGridTail secondState226 k) :
    SecondGridTail secondState222 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
