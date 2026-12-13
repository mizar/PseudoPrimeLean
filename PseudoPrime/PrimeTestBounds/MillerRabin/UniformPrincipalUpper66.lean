/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block8

/-! # Principal upper bound at cutoff 66 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 66 is at most 26397 / 10000. Join the checked
intervals through 924, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper66 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 66 n).re ≤
      26397 / 10000 := by
  have h0 := uniform_segment66_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment66_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment66_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment66_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment66_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment66_5
  have h6 := principalSegment_join (by decide) (by decide) h5 uniform_segment66_6
  have h7 := principalSegment_join (by decide) (by decide) h6 uniform_segment66_7
  have h8 := principalSegment_join (by decide) (by decide) h7 uniform_segment66_8
  have h := principal_upper_of_segment (v := 26397 / 10000) (by decide) h8 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
