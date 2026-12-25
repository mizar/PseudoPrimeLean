/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries262
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries262
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries250
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 251 through 262 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 251 through 254 to a verified suffix at state 254.
The kernel checks each block and the final record equality. -/
theorem second_extend_254 {k : ℕ} (h : SecondGridTail secondState254 k) :
    SecondGridTail secondState250 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 255 through 258 to a verified suffix at state 258.
The kernel checks each block and the final record equality. -/
theorem second_extend_258 {k : ℕ} (h : SecondGridTail secondState258 k) :
    SecondGridTail secondState254 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 259 through 262 to a verified suffix at state 262.
The kernel checks each block and the final record equality. -/
theorem second_extend_262 {k : ℕ} (h : SecondGridTail secondState262 k) :
    SecondGridTail secondState258 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
