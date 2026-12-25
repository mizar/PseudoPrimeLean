/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries454
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries454
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries442
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 443 through 454 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 443 through 446 to a verified suffix at state 446.
The kernel checks each block and the final record equality. -/
theorem second_extend_446 {k : ℕ} (h : SecondGridTail secondState446 k) :
    SecondGridTail secondState442 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 447 through 450 to a verified suffix at state 450.
The kernel checks each block and the final record equality. -/
theorem second_extend_450 {k : ℕ} (h : SecondGridTail secondState450 k) :
    SecondGridTail secondState446 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 451 through 454 to a verified suffix at state 454.
The kernel checks each block and the final record equality. -/
theorem second_extend_454 {k : ℕ} (h : SecondGridTail secondState454 k) :
    SecondGridTail secondState450 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
