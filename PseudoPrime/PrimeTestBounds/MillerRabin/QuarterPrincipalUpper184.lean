/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block10
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block11
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block12
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block13
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block14
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block15
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows184Block16

/-! # Principal upper bound at cutoff 184 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 184 is at most 9297 / 2000. Join the checked
intervals through 2576, apply finite support, and compare rational bounds. -/
public theorem quarter_principal_upper184_explicit :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 184 n).re ≤
      (9297 / 2000 : ℝ) := by
  have h0 := quarter_segment184_0
  have h1 := principalSegment_join (by decide) (by decide) h0 quarter_segment184_1
  have h2 := principalSegment_join (by decide) (by decide) h1 quarter_segment184_2
  have h3 := principalSegment_join (by decide) (by decide) h2 quarter_segment184_3
  have h4 := principalSegment_join (by decide) (by decide) h3 quarter_segment184_4
  have h5 := principalSegment_join (by decide) (by decide) h4 quarter_segment184_5
  have h6 := principalSegment_join (by decide) (by decide) h5 quarter_segment184_6
  have h7 := principalSegment_join (by decide) (by decide) h6 quarter_segment184_7
  have h8 := principalSegment_join (by decide) (by decide) h7 quarter_segment184_8
  have h9 := principalSegment_join (by decide) (by decide) h8 quarter_segment184_9
  have h10 := principalSegment_join (by decide) (by decide) h9 quarter_segment184_10
  have h11 := principalSegment_join (by decide) (by decide) h10 quarter_segment184_11
  have h12 := principalSegment_join (by decide) (by decide) h11 quarter_segment184_12
  have h13 := principalSegment_join (by decide) (by decide) h12 quarter_segment184_13
  have h14 := principalSegment_join (by decide) (by decide) h13 quarter_segment184_14
  have h15 := principalSegment_join (by decide) (by decide) h14 quarter_segment184_15
  have h16 := principalSegment_join (by decide) (by decide) h15 quarter_segment184_16
  have h := principal_upper_of_segment (v := 9297 / 2000) (by decide) h16 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
