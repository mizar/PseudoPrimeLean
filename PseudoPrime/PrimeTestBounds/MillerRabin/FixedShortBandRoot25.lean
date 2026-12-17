/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBracket
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # A certified main spectral zero for row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The left rational endpoint of the root interval on row 25. -/
def bandLeft25 : ℚ :=
  68703831894130792837074149706257325492897321 / 10 ^ 44

/-- The right endpoint is one unit in the 44th decimal place higher. -/
def bandRight25 : ℚ :=
  68703831894130792837074149706257325492897322 / 10 ^ 44

private theorem paired : lowRow25.Paired := by
  unfold ShortRow.Paired
  decide +kernel

private theorem positive : 1 / 10 ^ 40 ≤ bandPolynomial lowRow25.height bandLeft25 44 := by
  decide +kernel

private theorem negative : bandPolynomial lowRow25.height bandRight25 44 ≤ -(1 / 10 ^ 40) := by
  decide +kernel

/-- The main transform on row 25 has a root between two consecutive
rational endpoints. Opposite signs of the centered staircase transform
are certified by 44 terms of the sine expansion on each cell. -/
theorem band_root_25 :
    ∃ t ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
      (splineAngularFourier lowRow25.mainTest t).re = 0 := by
  exact
    low_row_25_valid.band_root (by decide +kernel) paired _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) positive negative

end PseudoPrime.PrimeTestBounds.MillerRabin
