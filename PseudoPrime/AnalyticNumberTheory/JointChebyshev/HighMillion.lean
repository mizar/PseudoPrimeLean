/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.FiniteBounds
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite

/-! # High segment through one million -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The complete finite high segment with its exact exit state. -/
theorem high_million : HighSegment := by
  exact sharp_to_high sharp_high

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
