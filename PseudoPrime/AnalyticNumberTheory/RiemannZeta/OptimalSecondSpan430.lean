/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced394
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced406
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced418
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced430

/-! # Second grid checks from block 383 through 430 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 430. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_383_430 {k : ℕ} (h : SecondGridTail secondState430 k) :
    SecondGridTail secondState382 (k + 48) := by
  have h418 := second_extend_422 (second_extend_426 (second_extend_430 h))
  have h406 := second_extend_410 (second_extend_414 (second_extend_418 h418))
  have h394 := second_extend_398 (second_extend_402 (second_extend_406 h406))
  exact second_extend_386 (second_extend_390 (second_extend_394 h394))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
