/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper46Block6

/-! # Principal upper bound at cutoff 46 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 46 is at most 21397 / 10000. Join the checked
intervals through 644, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper46 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 46 n).re ≤
      21397 / 10000 := by
  have h0 := uniform_segment46_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment46_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment46_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment46_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment46_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment46_5
  have h6 := principalSegment_join (by decide) (by decide) h5 uniform_segment46_6
  have h := principal_upper_of_segment (v := 21397 / 10000) (by decide) h6 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
