/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries82
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries82
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries70
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 71 through 82 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 71 through 74 to a verified suffix at state 74.
The kernel checks each block and the final record equality. -/
theorem second_extend_74 {k : ℕ} (h : SecondGridTail secondState74 k) :
    SecondGridTail secondState70 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 75 through 78 to a verified suffix at state 78.
The kernel checks each block and the final record equality. -/
theorem second_extend_78 {k : ℕ} (h : SecondGridTail secondState78 k) :
    SecondGridTail secondState74 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 79 through 82 to a verified suffix at state 82.
The kernel checks each block and the final record equality. -/
theorem second_extend_82 {k : ℕ} (h : SecondGridTail secondState82 k) :
    SecondGridTail secondState78 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
