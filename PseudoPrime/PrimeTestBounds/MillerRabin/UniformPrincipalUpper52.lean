/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block7

/-! # Principal upper bound at cutoff 52 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 52 is at most 11501 / 5000. Join the checked
intervals through 728, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper52 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 52 n).re ≤
      11501 / 5000 := by
  have h0 := uniform_segment52_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment52_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment52_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment52_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment52_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment52_5
  have h6 := principalSegment_join (by decide) (by decide) h5 uniform_segment52_6
  have h7 := principalSegment_join (by decide) (by decide) h6 uniform_segment52_7
  have h := principal_upper_of_segment (v := 11501 / 5000) (by decide) h7 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
