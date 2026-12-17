/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughFirst
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34Cells
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSecondBand
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThreeGaps

/-! # The two exceptional intervals in the low range -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The five auxiliary spectral comparisons left by the exact corrected
cutoffs. The first two use height row 25 and the others use row 34.
Each comparison includes both endpoints, the count bounds and parity. -/
def ShortBandChecks : Prop :=
  BandAux lowRow25.mainTest 70.18113 70.24533 800 0.1284 ∧
    BandAux lowRow25.mainTest 70.6733 70.67381 811 0.00102 ∧
    BandAux lowRow34.mainTest 88.67645 88.67777 1401 0.00264 ∧
    BandAux lowRow34.mainTest 88.87414 89.05285 1409 0.35742 ∧
    BandAux lowRow34.mainTest 89.06984 89.15966 1423 0.17964

/-- Under GRH the five auxiliary comparisons suffice through 93.00947.
Join the 88 ordinary cells with both exceptional bands, using the
index-four tests only in those bands. -/
theorem fixedShort_through_bands (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hs : ShortBandChecks) : LowInterval 24.5 93.00947 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have h := (fixedShort_through_first hg h1 h2).join (before_second_band hg.riemann)
  have hu := second_band_uniform hg.riemann h3 h4 h5
  exact (h.join (fixedShort_second_band hg hu)).join (after_second_band hg.riemann)

end PseudoPrime.PrimeTestBounds.MillerRabin
