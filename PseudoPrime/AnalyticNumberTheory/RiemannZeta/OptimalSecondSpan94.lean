/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced58
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced70
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced82
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced94

/-! # Second grid checks from block 47 through 94 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Join twelve verified runs to any suffix after snapshot 94. Each intermediate
state is the common boundary record of two adjacent runs. -/
theorem second_span_47_94 {k : ℕ} (h : SecondGridTail secondState94 k) :
    SecondGridTail secondState46 (k + 48) := by
  have h82 := second_extend_86 (second_extend_90 (second_extend_94 h))
  have h70 := second_extend_74 (second_extend_78 (second_extend_82 h82))
  have h58 := second_extend_62 (second_extend_66 (second_extend_70 h70))
  exact second_extend_50 (second_extend_54 (second_extend_58 h58))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
