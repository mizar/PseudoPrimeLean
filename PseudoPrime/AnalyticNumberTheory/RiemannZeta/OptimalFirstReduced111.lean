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

/-! # First grid checks for rotations 102 through 111 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 102 through 106 to a verified suffix at state 106.
The kernel checks each block and the final record equality. -/
theorem first_extend_106 {k : ℕ} (h : FirstGridTail firstState106 k) :
    FirstGridTail firstState101 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 107 through 111 to a verified suffix at state 111.
The kernel checks each block and the final record equality. -/
theorem first_extend_111 {k : ℕ} (h : FirstGridTail firstState111 k) :
    FirstGridTail firstState106 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
