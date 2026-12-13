/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows59Block6

/-! # Principal upper bound at cutoff 59 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 59 is at most 24891 / 10000. Join the checked
intervals through 826, apply finite support, and compare rational bounds. -/
public theorem quarter_principal_upper59_explicit :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 59 n).re ≤
      (24891 / 10000 : ℝ) := by
  have h0 := quarter_segment59_0
  have h1 := principalSegment_join (by decide) (by decide) h0 quarter_segment59_1
  have h2 := principalSegment_join (by decide) (by decide) h1 quarter_segment59_2
  have h3 := principalSegment_join (by decide) (by decide) h2 quarter_segment59_3
  have h4 := principalSegment_join (by decide) (by decide) h3 quarter_segment59_4
  have h5 := principalSegment_join (by decide) (by decide) h4 quarter_segment59_5
  have h6 := principalSegment_join (by decide) (by decide) h5 quarter_segment59_6
  have h := principal_upper_of_segment (v := 24891 / 10000) (by decide) h6 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
