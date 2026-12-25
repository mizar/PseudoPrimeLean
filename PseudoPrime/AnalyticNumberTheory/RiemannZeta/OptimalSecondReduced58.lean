/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries58
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries58
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries46
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 47 through 58 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 47 through 50 to a verified suffix at state 50.
The kernel checks each block and the final record equality. -/
theorem second_extend_50 {k : ℕ} (h : SecondGridTail secondState50 k) :
    SecondGridTail secondState46 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 51 through 54 to a verified suffix at state 54.
The kernel checks each block and the final record equality. -/
theorem second_extend_54 {k : ℕ} (h : SecondGridTail secondState54 k) :
    SecondGridTail secondState50 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 55 through 58 to a verified suffix at state 58.
The kernel checks each block and the final record equality. -/
theorem second_extend_58 {k : ℕ} (h : SecondGridTail secondState58 k) :
    SecondGridTail secondState54 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
