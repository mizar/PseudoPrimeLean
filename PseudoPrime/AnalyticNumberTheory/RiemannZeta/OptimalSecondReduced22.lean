/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries22
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries22
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries10
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 11 through 22 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 11 through 14 to a verified suffix at state 14.
The kernel checks each block and the final record equality. -/
theorem second_extend_14 {k : ℕ} (h : SecondGridTail secondState14 k) :
    SecondGridTail secondState10 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 15 through 18 to a verified suffix at state 18.
The kernel checks each block and the final record equality. -/
theorem second_extend_18 {k : ℕ} (h : SecondGridTail secondState18 k) :
    SecondGridTail secondState14 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 19 through 22 to a verified suffix at state 22.
The kernel checks each block and the final record equality. -/
theorem second_extend_22 {k : ℕ} (h : SecondGridTail secondState22 k) :
    SecondGridTail secondState18 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
