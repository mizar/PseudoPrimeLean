/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced346
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced358
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced370
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced382

/-! # Second grid checks from block 335 through 382 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 382. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_335_382 {k : ℕ} (h : SecondGridTail secondState382 k) :
    SecondGridTail secondState334 (k + 48) := by
  have h370 := second_extend_374 (second_extend_378 (second_extend_382 h))
  have h358 := second_extend_362 (second_extend_366 (second_extend_370 h370))
  have h346 := second_extend_350 (second_extend_354 (second_extend_358 h358))
  exact second_extend_338 (second_extend_342 (second_extend_346 h346))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
