/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper40Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper40Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper40Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper40Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper40Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper40Block5

/-! # Principal upper bound at cutoff 40 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 40 is at most 4919 / 2500. Join the checked
intervals through 560, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper40 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 40 n).re ≤
      4919 / 2500 := by
  have h0 := uniform_segment40_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment40_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment40_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment40_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment40_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment40_5
  have h := principal_upper_of_segment (v := 4919 / 2500) (by decide) h5 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
