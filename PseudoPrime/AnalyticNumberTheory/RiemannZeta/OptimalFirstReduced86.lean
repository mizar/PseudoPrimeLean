/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries111
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries111
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # First grid checks for rotations 72 through 86 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 72 through 76 to a verified suffix at state 76.
The kernel checks each block and the final record equality. -/
theorem first_extend_76 {k : ℕ} (h : FirstGridTail firstState76 k) :
    FirstGridTail firstState71 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 77 through 81 to a verified suffix at state 81.
The kernel checks each block and the final record equality. -/
theorem first_extend_81 {k : ℕ} (h : FirstGridTail firstState81 k) :
    FirstGridTail firstState76 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 82 through 86 to a verified suffix at state 86.
The kernel checks each block and the final record equality. -/
theorem first_extend_86 {k : ℕ} (h : FirstGridTail firstState86 k) :
    FirstGridTail firstState81 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
