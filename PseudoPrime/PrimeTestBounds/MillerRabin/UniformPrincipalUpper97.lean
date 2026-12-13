/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block10
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block11

/-! # Principal upper bound at cutoff 97 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 97 is at most 163731 / 50000. Join the checked
intervals through 1358, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper97 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 97 n).re ≤
      163731 / 50000 := by
  have h0 := uniform_segment97_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment97_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment97_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment97_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment97_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment97_5
  have h6 := principalSegment_join (by decide) (by decide) h5 uniform_segment97_6
  have h7 := principalSegment_join (by decide) (by decide) h6 uniform_segment97_7
  have h8 := principalSegment_join (by decide) (by decide) h7 uniform_segment97_8
  have h9 := principalSegment_join (by decide) (by decide) h8 uniform_segment97_9
  have h10 := principalSegment_join (by decide) (by decide) h9 uniform_segment97_10
  have h11 := principalSegment_join (by decide) (by decide) h10 uniform_segment97_11
  have h := principal_upper_of_segment (v := 163731 / 50000) (by decide) h11 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
