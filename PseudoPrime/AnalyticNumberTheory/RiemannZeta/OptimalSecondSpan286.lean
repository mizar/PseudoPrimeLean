/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced250
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced262
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced274
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced286

/-! # Second grid checks from block 239 through 286 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 286. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_239_286 {k : ℕ} (h : SecondGridTail secondState286 k) :
    SecondGridTail secondState238 (k + 48) := by
  have h274 := second_extend_278 (second_extend_282 (second_extend_286 h))
  have h262 := second_extend_266 (second_extend_270 (second_extend_274 h274))
  have h250 := second_extend_254 (second_extend_258 (second_extend_262 h262))
  exact second_extend_242 (second_extend_246 (second_extend_250 h250))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
