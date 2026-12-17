/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBracket
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # A certified main spectral zero for row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The left rational endpoint of the root interval on row 34. -/
def bandLeft34 : ℚ :=
  63029210838512232727320469102266292815354355 / 10 ^ 44

/-- The right endpoint is one unit in the 44th decimal place higher. -/
def bandRight34 : ℚ :=
  63029210838512232727320469102266292815354356 / 10 ^ 44

private theorem paired : lowRow34.Paired := by
  unfold ShortRow.Paired
  decide +kernel

private theorem positive : 1 / 10 ^ 40 ≤ bandPolynomial lowRow34.height bandLeft34 44 := by
  decide +kernel

private theorem negative : bandPolynomial lowRow34.height bandRight34 44 ≤ -(1 / 10 ^ 40) := by
  decide +kernel

/-- The main transform on row 34 has a root between two consecutive
rational endpoints. Opposite signs of the centered staircase transform
are certified by 44 terms of the sine expansion on each cell. -/
theorem band_root_34 :
    ∃ t ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
      (splineAngularFourier lowRow34.mainTest t).re = 0 := by
  exact
    low_row_34_valid.band_root (by decide +kernel) paired _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) positive negative

end PseudoPrime.PrimeTestBounds.MillerRabin
