/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries238
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries238
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries226
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 227 through 238 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 227 through 230 to a verified suffix at state 230.
The kernel checks each block and the final record equality. -/
theorem second_extend_230 {k : ℕ} (h : SecondGridTail secondState230 k) :
    SecondGridTail secondState226 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 231 through 234 to a verified suffix at state 234.
The kernel checks each block and the final record equality. -/
theorem second_extend_234 {k : ℕ} (h : SecondGridTail secondState234 k) :
    SecondGridTail secondState230 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 235 through 238 to a verified suffix at state 238.
The kernel checks each block and the final record equality. -/
theorem second_extend_238 {k : ℕ} (h : SecondGridTail secondState238 k) :
    SecondGridTail secondState234 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
