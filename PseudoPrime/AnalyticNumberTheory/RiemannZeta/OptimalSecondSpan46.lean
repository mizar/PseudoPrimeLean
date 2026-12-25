/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced34
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondReduced46

/-! # Linking blocks 23 through 46 on the second grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Prepend six independent four-block runs to a suffix starting at snapshot 46.
Only the shared boundary records are needed to link the two groups of twelve. -/
theorem second_span_23_46 {k : ℕ} (h : SecondGridTail secondState46 k) :
    SecondGridTail secondState22 (k + 24) := by
  have h34 := second_extend_38 (second_extend_42 (second_extend_46 h))
  exact second_extend_26 (second_extend_30 (second_extend_34 h34))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
