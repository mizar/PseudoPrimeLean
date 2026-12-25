/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries70
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries70
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries58
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 59 through 70 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 59 through 62 to a verified suffix at state 62.
The kernel checks each block and the final record equality. -/
theorem second_extend_62 {k : ℕ} (h : SecondGridTail secondState62 k) :
    SecondGridTail secondState58 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 63 through 66 to a verified suffix at state 66.
The kernel checks each block and the final record equality. -/
theorem second_extend_66 {k : ℕ} (h : SecondGridTail secondState66 k) :
    SecondGridTail secondState62 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 67 through 70 to a verified suffix at state 70.
The kernel checks each block and the final record equality. -/
theorem second_extend_70 {k : ℕ} (h : SecondGridTail secondState70 k) :
    SecondGridTail secondState66 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
