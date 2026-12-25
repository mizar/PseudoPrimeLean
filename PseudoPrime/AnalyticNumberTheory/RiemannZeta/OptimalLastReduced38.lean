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

/-! # Last grid checks for rotations 27 through 38 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 27 through 30 to a verified suffix at state 30.
The kernel checks each block and the final record equality. -/
theorem last_extend_30 {k : ℕ} (h : LastGridTail lastState30 k) :
    LastGridTail lastState26 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 31 through 34 to a verified suffix at state 34.
The kernel checks each block and the final record equality. -/
theorem last_extend_34 {k : ℕ} (h : LastGridTail lastState34 k) :
    LastGridTail lastState30 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 35 through 38 to a verified suffix at state 38.
The kernel checks each block and the final record equality. -/
theorem last_extend_38 {k : ℕ} (h : LastGridTail lastState38 k) :
    LastGridTail lastState34 (k + 4) := by
  refine last_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
