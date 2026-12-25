/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries286
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries286
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries274
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 275 through 286 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 275 through 278 to a verified suffix at state 278.
The kernel checks each block and the final record equality. -/
theorem second_extend_278 {k : ℕ} (h : SecondGridTail secondState278 k) :
    SecondGridTail secondState274 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 279 through 282 to a verified suffix at state 282.
The kernel checks each block and the final record equality. -/
theorem second_extend_282 {k : ℕ} (h : SecondGridTail secondState282 k) :
    SecondGridTail secondState278 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 283 through 286 to a verified suffix at state 286.
The kernel checks each block and the final record equality. -/
theorem second_extend_286 {k : ℕ} (h : SecondGridTail secondState286 k) :
    SecondGridTail secondState282 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
