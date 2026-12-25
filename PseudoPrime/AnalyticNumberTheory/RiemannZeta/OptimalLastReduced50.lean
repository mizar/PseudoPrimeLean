/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBoundaries63
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBoundaries63
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Last grid checks for rotations 39 through 50 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 39 through 42 to a verified suffix at state 42.
The kernel checks each block and the final record equality. -/
theorem last_extend_42 {k : ℕ} (h : LastGridTail lastState42 k) :
    LastGridTail lastState38 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 43 through 46 to a verified suffix at state 46.
The kernel checks each block and the final record equality. -/
theorem last_extend_46 {k : ℕ} (h : LastGridTail lastState46 k) :
    LastGridTail lastState42 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 47 through 50 to a verified suffix at state 50.
The kernel checks each block and the final record equality. -/
theorem last_extend_50 {k : ℕ} (h : LastGridTail lastState50 k) :
    LastGridTail lastState46 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
