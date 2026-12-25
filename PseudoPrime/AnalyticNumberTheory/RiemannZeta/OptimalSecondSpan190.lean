/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced154
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced166
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced178
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced190

/-! # Second grid checks from block 143 through 190 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 190. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_143_190 {k : ℕ} (h : SecondGridTail secondState190 k) :
    SecondGridTail secondState142 (k + 48) := by
  have h178 := second_extend_182 (second_extend_186 (second_extend_190 h))
  have h166 := second_extend_170 (second_extend_174 (second_extend_178 h178))
  have h154 := second_extend_158 (second_extend_162 (second_extend_166 h166))
  exact second_extend_146 (second_extend_150 (second_extend_154 h154))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
