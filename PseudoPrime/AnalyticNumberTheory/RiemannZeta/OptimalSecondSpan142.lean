/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced106
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced118
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced130
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced142

/-! # Second grid checks from block 95 through 142 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 142. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_95_142 {k : ℕ} (h : SecondGridTail secondState142 k) :
    SecondGridTail secondState94 (k + 48) := by
  have h130 := second_extend_134 (second_extend_138 (second_extend_142 h))
  have h118 := second_extend_122 (second_extend_126 (second_extend_130 h130))
  have h106 := second_extend_110 (second_extend_114 (second_extend_118 h118))
  exact second_extend_98 (second_extend_102 (second_extend_106 h106))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
