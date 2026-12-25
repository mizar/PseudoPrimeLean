/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced202
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced214
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced226
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced238

/-! # Second grid checks from block 191 through 238 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 238. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_191_238 {k : ℕ} (h : SecondGridTail secondState238 k) :
    SecondGridTail secondState190 (k + 48) := by
  have h226 := second_extend_230 (second_extend_234 (second_extend_238 h))
  have h214 := second_extend_218 (second_extend_222 (second_extend_226 h226))
  have h202 := second_extend_206 (second_extend_210 (second_extend_214 h214))
  exact second_extend_194 (second_extend_198 (second_extend_202 h202))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
