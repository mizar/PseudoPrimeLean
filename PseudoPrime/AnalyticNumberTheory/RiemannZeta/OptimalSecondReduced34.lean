/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries34
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries34
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries22
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 23 through 34 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 23 through 26 to a verified suffix at state 26.
The kernel checks each block and the final record equality. -/
theorem second_extend_26 {k : ℕ} (h : SecondGridTail secondState26 k) :
    SecondGridTail secondState22 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 27 through 30 to a verified suffix at state 30.
The kernel checks each block and the final record equality. -/
theorem second_extend_30 {k : ℕ} (h : SecondGridTail secondState30 k) :
    SecondGridTail secondState26 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 31 through 34 to a verified suffix at state 34.
The kernel checks each block and the final record equality. -/
theorem second_extend_34 {k : ℕ} (h : SecondGridTail secondState34 k) :
    SecondGridTail secondState30 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
