/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56First
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block10
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block11
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block12
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block13
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block14
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUpperRows56Block15

/-! # Principal upper bound at cutoff 56 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 56 is at most 2415 / 1000. Join the checked
intervals through 784, apply finite support, and compare rational bounds. -/
public theorem quarter_principal_upper56_explicit :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 56 n).re ≤
      (2415 / 1000 : ℝ) := by
  have h0 := quarter_segment56_0
  have h1 := principalSegment_join (by decide) (by decide) h0 quarter_segment56_1
  have h2 := principalSegment_join (by decide) (by decide) h1 quarter_segment56_2
  have h3 := principalSegment_join (by decide) (by decide) h2 quarter_segment56_3
  have h4 := principalSegment_join (by decide) (by decide) h3 quarter_segment56_4
  have h5 := principalSegment_join (by decide) (by decide) h4 quarter_segment56_5
  have h6 := principalSegment_join (by decide) (by decide) h5 quarter_segment56_6
  have h7 := principalSegment_join (by decide) (by decide) h6 quarter_segment56_7
  have h8 := principalSegment_join (by decide) (by decide) h7 quarter_segment56_8
  have h9 := principalSegment_join (by decide) (by decide) h8 quarter_segment56_9
  have h10 := principalSegment_join (by decide) (by decide) h9 quarter_segment56_10
  have h11 := principalSegment_join (by decide) (by decide) h10 quarter_segment56_11
  have h12 := principalSegment_join (by decide) (by decide) h11 quarter_segment56_12
  have h13 := principalSegment_join (by decide) (by decide) h12 quarter_segment56_13
  have h14 := principalSegment_join (by decide) (by decide) h13 quarter_segment56_14
  have h15 := principalSegment_join (by decide) (by decide) h14 quarter_segment56_15
  have h := principal_upper_of_segment (v := 2415 / 1000) (by decide) h15 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
