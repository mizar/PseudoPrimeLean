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

/-! # Last grid checks for rotations 15 through 26 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 15 through 18 to a verified suffix at state 18.
The kernel checks each block and the final record equality. -/
theorem last_extend_18 {k : ℕ} (h : LastGridTail lastState18 k) :
    LastGridTail lastState14 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 19 through 22 to a verified suffix at state 22.
The kernel checks each block and the final record equality. -/
theorem last_extend_22 {k : ℕ} (h : LastGridTail lastState22 k) :
    LastGridTail lastState18 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 23 through 26 to a verified suffix at state 26.
The kernel checks each block and the final record equality. -/
theorem last_extend_26 {k : ℕ} (h : LastGridTail lastState26 k) :
    LastGridTail lastState22 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
