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

/-! # Last grid checks for rotations 51 through 63 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 51 through 54 to a verified suffix at state 54.
The kernel checks each block and the final record equality. -/
theorem last_extend_54 {k : ℕ} (h : LastGridTail lastState54 k) :
    LastGridTail lastState50 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 55 through 58 to a verified suffix at state 58.
The kernel checks each block and the final record equality. -/
theorem last_extend_58 {k : ℕ} (h : LastGridTail lastState58 k) :
    LastGridTail lastState54 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 59 through 63 to a verified suffix at state 63.
The kernel checks each block and the final record equality. -/
theorem last_extend_63 {k : ℕ} (h : LastGridTail lastState63 k) :
    LastGridTail lastState58 (k + 5) := by
  refine last_run_tail (j := 5) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
