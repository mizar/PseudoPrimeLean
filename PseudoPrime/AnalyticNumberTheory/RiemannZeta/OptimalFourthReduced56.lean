/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBoundaries56
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Fourth grid checks for rotations 47 through 56 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 47 through 51 to a verified suffix at state 51.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_51 {k : ℕ} (h : FourthGridTail fourthState51 k) :
    FourthGridTail fourthState46 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

/-- Prepend rotations 52 through 56 to a verified suffix at state 56.
The kernel checks each block and the final record equality. -/
theorem fourth_extend_56 {k : ℕ} (h : FourthGridTail fourthState56 k) :
    FourthGridTail fourthState51 (k + 5) := by
  refine fourth_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
