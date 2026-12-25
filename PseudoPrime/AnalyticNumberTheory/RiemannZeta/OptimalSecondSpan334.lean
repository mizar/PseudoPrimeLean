/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced298
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced310
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced322
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced334

/-! # Second grid checks from block 287 through 334 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 334. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_287_334 {k : ℕ} (h : SecondGridTail secondState334 k) :
    SecondGridTail secondState286 (k + 48) := by
  have h322 := second_extend_326 (second_extend_330 (second_extend_334 h))
  have h310 := second_extend_314 (second_extend_318 (second_extend_322 h322))
  have h298 := second_extend_302 (second_extend_306 (second_extend_310 h310))
  exact second_extend_290 (second_extend_294 (second_extend_298 h298))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
