/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLimits
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # Conductor and gamma enclosures for row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The origin to eight decimal places and the finite correction
gamma value to six decimal places on row 25, rounded outwards. -/
def bandLimits25 : BandLimits :=
  ⟨⟨13819154 * 10 ^ 32, 13819155 * 10 ^ 32⟩,
   ⟨-235291 * 10 ^ 34, -235290 * 10 ^ 34⟩⟩

-- The kernel evaluates twelve Horner recurrences of depth 1600.
set_option maxRecDepth 16000 in
private theorem limits_check :
    bandLimits25.check bandBox25 bandOrigin25 lowRow25 := by
  decide +kernel

/-- Both numerical bounds on row 25 hold at every point of the
bracket by the certified ratios and the central solution bounds. -/
theorem band_limits_25 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ)) :
    bandLimits25.Valid lowRow25 a := by
  exact (band_box_25 ha).limits (band_origin_25 ha) low_row_25_valid limits_check

end PseudoPrime.PrimeTestBounds.MillerRabin
