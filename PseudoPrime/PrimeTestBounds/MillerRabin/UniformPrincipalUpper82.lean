/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block10

/-! # Principal upper bound at cutoff 82 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 82 is at most 29835 / 10000. Join the checked
intervals through 1148, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper82 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 82 n).re ≤
      29835 / 10000 := by
  have h0 := uniform_segment82_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment82_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment82_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment82_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment82_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment82_5
  have h6 := principalSegment_join (by decide) (by decide) h5 uniform_segment82_6
  have h7 := principalSegment_join (by decide) (by decide) h6 uniform_segment82_7
  have h8 := principalSegment_join (by decide) (by decide) h7 uniform_segment82_8
  have h9 := principalSegment_join (by decide) (by decide) h8 uniform_segment82_9
  have h10 := principalSegment_join (by decide) (by decide) h9 uniform_segment82_10
  have h := principal_upper_of_segment (v := 29835 / 10000) (by decide) h10 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
