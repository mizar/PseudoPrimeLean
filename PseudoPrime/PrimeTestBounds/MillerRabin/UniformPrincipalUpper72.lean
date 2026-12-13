/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block9

/-! # Principal upper bound at cutoff 72 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full principal series at cutoff 72 is at most 69333 / 25000. Join the checked
intervals through 1008, apply finite support, and compare rational bounds. -/
public theorem uniform_principal_upper72 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 72 n).re ≤
      69333 / 25000 := by
  have h0 := uniform_segment72_0
  have h1 := principalSegment_join (by decide) (by decide) h0 uniform_segment72_1
  have h2 := principalSegment_join (by decide) (by decide) h1 uniform_segment72_2
  have h3 := principalSegment_join (by decide) (by decide) h2 uniform_segment72_3
  have h4 := principalSegment_join (by decide) (by decide) h3 uniform_segment72_4
  have h5 := principalSegment_join (by decide) (by decide) h4 uniform_segment72_5
  have h6 := principalSegment_join (by decide) (by decide) h5 uniform_segment72_6
  have h7 := principalSegment_join (by decide) (by decide) h6 uniform_segment72_7
  have h8 := principalSegment_join (by decide) (by decide) h7 uniform_segment72_8
  have h9 := principalSegment_join (by decide) (by decide) h8 uniform_segment72_9
  have h := principal_upper_of_segment (v := 69333 / 25000) (by decide) h9 (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
