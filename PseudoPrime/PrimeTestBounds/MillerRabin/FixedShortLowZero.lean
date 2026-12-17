/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00

/-! # Low grid 0 with ten input heights per coarse cell -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The fine staircase for low comparison zero repeats each signed
block sum ten times. Its autocorrelation uses the common mesh of 1/100. -/
def lowGridZero (i : ℕ) : ℝ :=
  lowRow0.fine i

/-- Low row zero has the stated positive energy. Its normalized gamma
correction times the energy is at most the checked integer. Specialize
the shared row certificate to the first comparison. -/
theorem low_zero_gamma :
    (∑ i ∈ Finset.range 1600, lowGridZero i ^ 2) = 26301329439700797868320 ∧
      26301329439700797868320 * compactEvenGamma (gridCorrelation 1600 (1 / 100) lowGridZero) ≤
        -114689546551169065056039 := by
  constructor
  · simpa only [lowRow0, Nat.cast_ofNat] using! low_row_0_valid.energy
  · simpa only [lowRow0, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat] using! low_row_0_valid.gamma

end PseudoPrime.PrimeTestBounds.MillerRabin
