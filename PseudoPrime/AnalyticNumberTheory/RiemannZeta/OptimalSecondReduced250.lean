/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries250
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries250
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries238
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 239 through 250 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 239 through 242 to a verified suffix at state 242.
The kernel checks each block and the final record equality. -/
theorem second_extend_242 {k : ℕ} (h : SecondGridTail secondState242 k) :
    SecondGridTail secondState238 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 243 through 246 to a verified suffix at state 246.
The kernel checks each block and the final record equality. -/
theorem second_extend_246 {k : ℕ} (h : SecondGridTail secondState246 k) :
    SecondGridTail secondState242 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 247 through 250 to a verified suffix at state 250.
The kernel checks each block and the final record equality. -/
theorem second_extend_250 {k : ℕ} (h : SecondGridTail secondState250 k) :
    SecondGridTail secondState246 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
