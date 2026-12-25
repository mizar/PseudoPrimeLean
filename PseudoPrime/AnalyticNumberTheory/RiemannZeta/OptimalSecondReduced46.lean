/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries46
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries46
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries34
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 35 through 46 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 35 through 38 to a verified suffix at state 38.
The kernel checks each block and the final record equality. -/
theorem second_extend_38 {k : ℕ} (h : SecondGridTail secondState38 k) :
    SecondGridTail secondState34 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 39 through 42 to a verified suffix at state 42.
The kernel checks each block and the final record equality. -/
theorem second_extend_42 {k : ℕ} (h : SecondGridTail secondState42 k) :
    SecondGridTail secondState38 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 43 through 46 to a verified suffix at state 46.
The kernel checks each block and the final record equality. -/
theorem second_extend_46 {k : ℕ} (h : SecondGridTail secondState46 k) :
    SecondGridTail secondState42 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
