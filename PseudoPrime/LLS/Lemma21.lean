/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.HadamardLimit

/-!
# The analytic and finite-sum interfaces for LLS Lemma 2.1

This file separates the Riemann explicit-formula estimate from the finite character-sum
decomposition used in Section 3.1.  The analytic proposition is the precise lower-bound direction
consumed later; it does not expose the paper's auxiliary `θ` parameter.
-/

@[expose] public section

namespace PseudoPrime.LLS

/--
The lower-bound direction of LLS Lemma 2.1 needed in Part 1.

The input is `x > 1`.  The omitted positive trivial-zero series is discarded, and the RH zero
contribution is bounded below by `-2 |B| (sqrt x + 1)`.
-/
def LLSRiemannWeightedLowerBound : Prop :=
  ∀ x : ℝ,
    1 < x →
      x - Real.log (2 * Real.pi) * Real.log x - 1 -
          2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass * (Real.sqrt x + 1) ≤
        AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x

end PseudoPrime.LLS
