/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPhaseRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Origin bound for row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- The kernel unfolds 1600 nested backward steps and their interval projections.
set_option maxRecDepth 16000 in
private theorem central_check :
    bandBox34.central lowRow34 bandPhase34 := by
  decide +kernel

/-- For every a in the root bracket of row 34, the absolute
correction at zero is at most one. The kernel checks the four
scaled state coordinates by directed propagation from knot 1600. -/
theorem band_central_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    let c := lowRow34.bandC (a ^ 2)
    let d := -2 * c * lowRow34.bandU (a ^ 2)
    |bandCorrection lowRow34.mainTest a c d 0| ≤ 1 := by
  exact (band_box_34 ha).central_bound low_row_34_valid (by decide +kernel)
    band_phase_34 ha central_check

end PseudoPrime.PrimeTestBounds.MillerRabin
