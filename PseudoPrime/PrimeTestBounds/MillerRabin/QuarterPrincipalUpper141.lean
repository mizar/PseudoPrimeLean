/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block10
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block11
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block12
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows141Block13

/-! # Principal upper bound at cutoff 141 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 141 is at most 10087 / 2500. Join the checked
intervals through 1974, apply finite support, and compare rational bounds. -/
public theorem quarter_principal_upper141_explicit :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 141 n).re ≤
      (10087 / 2500 : ℝ) := by
  have h0 := quarter_segment141_0
  have h1 := principalSegment_join (by decide) (by decide) h0 quarter_segment141_1
  have h2 := principalSegment_join (by decide) (by decide) h1 quarter_segment141_2
  have h3 := principalSegment_join (by decide) (by decide) h2 quarter_segment141_3
  have h4 := principalSegment_join (by decide) (by decide) h3 quarter_segment141_4
  have h5 := principalSegment_join (by decide) (by decide) h4 quarter_segment141_5
  have h6 := principalSegment_join (by decide) (by decide) h5 quarter_segment141_6
  have h7 := principalSegment_join (by decide) (by decide) h6 quarter_segment141_7
  have h8 := principalSegment_join (by decide) (by decide) h7 quarter_segment141_8
  have h9 := principalSegment_join (by decide) (by decide) h8 quarter_segment141_9
  have h10 := principalSegment_join (by decide) (by decide) h9 quarter_segment141_10
  have h11 := principalSegment_join (by decide) (by decide) h10 quarter_segment141_11
  have h12 := principalSegment_join (by decide) (by decide) h11 quarter_segment141_12
  have h13 := principalSegment_join (by decide) (by decide) h12 quarter_segment141_13
  have h := principal_upper_of_segment (v := 10087 / 2500) (by decide) h13 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
