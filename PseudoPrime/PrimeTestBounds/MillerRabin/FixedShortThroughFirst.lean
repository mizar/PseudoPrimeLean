/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowAfterBand
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTwoGaps

/-! # Joining the first 61 ordinary intervals and the first band -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- With the two auxiliary comparisons at the start of the first
band, GRH gives the low interval through 80.72237. Extract RH at level
one for both the ordinary and four-character estimates. -/
theorem fixedShort_through_first
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (h1 : BandAux lowRow25.mainTest 70.18113 70.24533 800 0.1284)
    (h2 : BandAux lowRow25.mainTest 70.6733 70.67381 811 0.00102) :
    LowInterval 24.5 80.72237 := by
  exact (fixedShort_two_gaps hg.riemann hg h1 h2).join (fixedShort_after_band hg.riemann)

end PseudoPrime.PrimeTestBounds.MillerRabin
