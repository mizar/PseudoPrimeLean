/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLimits
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Conductor and gamma enclosures for row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The origin to eight decimal places and the finite correction
gamma value to six decimal places on row 34, rounded outwards. -/
def bandLimits34 : BandLimits :=
  ⟨⟨16786880 * 10 ^ 32, 16786881 * 10 ^ 32⟩,
   ⟨-421291 * 10 ^ 34, -421290 * 10 ^ 34⟩⟩

-- The kernel evaluates twelve Horner recurrences of depth 1600.
set_option maxRecDepth 16000 in
private theorem limits_check :
    bandLimits34.check bandBox34 bandOrigin34 lowRow34 := by
  decide +kernel

/-- Both numerical bounds on row 34 hold at every point of the
bracket by the certified ratios and the central solution bounds. -/
theorem band_limits_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    bandLimits34.Valid lowRow34 a := by
  exact (band_box_34 ha).limits (band_origin_34 ha) low_row_34_valid limits_check

end PseudoPrime.PrimeTestBounds.MillerRabin
