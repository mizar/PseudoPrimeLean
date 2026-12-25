/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries178
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries178
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBoundaries166
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Second grid checks for rotations 167 through 178 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release the reduction cache between consecutive block checks.
set_option Elab.async false

/-- Prepend rotations 167 through 170 to a verified suffix at state 170.
The kernel checks each block and the final record equality. -/
theorem second_extend_170 {k : ℕ} (h : SecondGridTail secondState170 k) :
    SecondGridTail secondState166 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 171 through 174 to a verified suffix at state 174.
The kernel checks each block and the final record equality. -/
theorem second_extend_174 {k : ℕ} (h : SecondGridTail secondState174 k) :
    SecondGridTail secondState170 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

/-- Prepend rotations 175 through 178 to a verified suffix at state 178.
The kernel checks each block and the final record equality. -/
theorem second_extend_178 {k : ℕ} (h : SecondGridTail secondState178 k) :
    SecondGridTail secondState174 (k + 4) := by
  refine second_run_tail (j := 4) ?_ h
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
