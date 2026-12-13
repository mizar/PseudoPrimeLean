/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows109Block10

/-! # Principal upper bound at cutoff 109 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 109 is at most 35102 / 10000. Join the checked
intervals through 1526, apply finite support, and compare rational bounds. -/
public theorem quarter_principal_upper109_explicit :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 109 n).re ≤
      (35102 / 10000 : ℝ) := by
  have h0 := quarter_segment109_0
  have h1 := principalSegment_join (by decide) (by decide) h0 quarter_segment109_1
  have h2 := principalSegment_join (by decide) (by decide) h1 quarter_segment109_2
  have h3 := principalSegment_join (by decide) (by decide) h2 quarter_segment109_3
  have h4 := principalSegment_join (by decide) (by decide) h3 quarter_segment109_4
  have h5 := principalSegment_join (by decide) (by decide) h4 quarter_segment109_5
  have h6 := principalSegment_join (by decide) (by decide) h5 quarter_segment109_6
  have h7 := principalSegment_join (by decide) (by decide) h6 quarter_segment109_7
  have h8 := principalSegment_join (by decide) (by decide) h7 quarter_segment109_8
  have h9 := principalSegment_join (by decide) (by decide) h8 quarter_segment109_9
  have h10 := principalSegment_join (by decide) (by decide) h9 quarter_segment109_10
  have h := principal_upper_of_segment (v := 35102 / 10000) (by decide) h10 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
