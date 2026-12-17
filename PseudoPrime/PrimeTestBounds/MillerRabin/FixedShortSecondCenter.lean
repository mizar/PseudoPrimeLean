/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCenter
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # The second main test at zero frequency -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The main spectrum is nonnegative everywhere and exceeds eight at
zero on row 34. Thus a total cap below eight rules out a central zero. -/
theorem second_band_spectrum :
    (∀ t, 0 ≤ (splineAngularFourier lowRow34.mainTest t).re) ∧
      8 < (splineAngularFourier lowRow34.mainTest 0).re := by
  have hl : lowRow34.s * lowRow34.n = 1600 := by decide +kernel
  have hw : lowRow34.W = 293724914483526857338 := by decide +kernel
  have hs : ∑ i ∈ Finset.range 1600, lowRow34.height (i / lowRow34.s) =
      517714927902 := by decide +kernel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp⟩ := low_row_34_valid.low_test hl
  refine ⟨hp, ?_⟩
  rw [low_row_34_valid.central, hl, hw, hs]
  norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
