/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # First grid checks for rotations 47 through 56 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 47 through 51 to a verified suffix at state 51.
The kernel checks each block and the final record equality. -/
theorem first_extend_51 {k : ℕ} (h : FirstGridTail firstState51 k) :
    FirstGridTail firstState46 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 52 through 56 to a verified suffix at state 56.
The kernel checks each block and the final record equality. -/
theorem first_extend_56 {k : ℕ} (h : FirstGridTail firstState56 k) :
    FirstGridTail firstState51 (k + 5) := by
  refine first_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
