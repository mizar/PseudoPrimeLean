/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries94
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries94
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries82
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 83 through 94 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 83 through 86 to a verified suffix at state 86.
The kernel checks each block and the final record equality. -/
theorem second_extend_86 {k : ℕ} (h : SecondGridTail secondState86 k) :
    SecondGridTail secondState82 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 87 through 90 to a verified suffix at state 90.
The kernel checks each block and the final record equality. -/
theorem second_extend_90 {k : ℕ} (h : SecondGridTail secondState90 k) :
    SecondGridTail secondState86 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 91 through 94 to a verified suffix at state 94.
The kernel checks each block and the final record equality. -/
theorem second_extend_94 {k : ℕ} (h : SecondGridTail secondState94 k) :
    SecondGridTail secondState90 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
