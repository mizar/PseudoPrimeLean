/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.SequentialNodeLookup
public import PseudoPrime.AnalyticNumberTheory.Gamma.RationalResolventApproximation

/-! # Sequential lookup for finite Gamma node intervals -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Input: ten grid numerators and a resolvent node. Definition: consecutive millionth
endpoints selected by the fixed node order. Output: a rational power interval.
Role: supply compact data whose twentieth-power checks are verified in the seed certificates. -/
def smallSeedRatios (rs : List ℕ) (a : ℚ) : ℚ × ℚ :=
  let r := Analysis.sequentialNodeLookup (gammaResolventCoefficients.map Prod.fst) rs a
  ((r : ℚ) / 1000000, ((r + 1 : ℕ) : ℚ) / 1000000)

end PseudoPrime.AnalyticNumberTheory.Gamma
