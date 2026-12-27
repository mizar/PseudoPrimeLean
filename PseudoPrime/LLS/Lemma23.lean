/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveComparison
public import PseudoPrime.Analysis.RealLog

/-! # Riemann reciprocal lower bound from LLS Lemma 2.4 -/

@[expose] public section

namespace PseudoPrime.LLS

/-- The Riemann reciprocal lower estimate used from LLS Lemma 2.4. -/
def LLSRiemannReciprocalLowerBound : Prop :=
  ∀ x : ℝ,
    2 ≤ x → Real.log x - 8 / 5 ≤ AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtSum x

end PseudoPrime.LLS
