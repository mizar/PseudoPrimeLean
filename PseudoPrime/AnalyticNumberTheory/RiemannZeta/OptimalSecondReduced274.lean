/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries274
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries274
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries262
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 263 through 274 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 263 through 266 to a verified suffix at state 266.
The kernel checks each block and the final record equality. -/
theorem second_extend_266 {k : ℕ} (h : SecondGridTail secondState266 k) :
    SecondGridTail secondState262 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 267 through 270 to a verified suffix at state 270.
The kernel checks each block and the final record equality. -/
theorem second_extend_270 {k : ℕ} (h : SecondGridTail secondState270 k) :
    SecondGridTail secondState266 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 271 through 274 to a verified suffix at state 274.
The kernel checks each block and the final record equality. -/
theorem second_extend_274 {k : ℕ} (h : SecondGridTail secondState274 k) :
    SecondGridTail secondState270 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
