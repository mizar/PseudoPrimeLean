/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPhaseRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox34
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandOrigin
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Origin bound for row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The two scaled solution values at the origin of row 34,
rounded outwards at the common spectral scale. -/
def bandOrigin34 : BandOrigin :=
  ⟨⟨8907582363323825326397658255814261245993, 8907582363323825326397658255815413943938⟩,
    ⟨15361652811392716369511447125252631259578, 15361652811392716369511447125258453195122⟩⟩

-- The kernel unfolds 1600 nested backward steps and their interval projections.
set_option maxRecDepth 16000 in
private theorem central_check :
    bandBox34.central lowRow34 bandPhase34 ∧ bandOrigin34.check bandBox34 lowRow34 bandPhase34 := by
  decide +kernel

/-- For every a in the root bracket of row 34, the absolute
correction at zero is at most one. The kernel checks the four
scaled state coordinates by directed propagation from knot 1600. -/
theorem band_central_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    let c := lowRow34.bandC (a ^ 2)
    let d := -2 * c * lowRow34.bandU (a ^ 2)
    |bandCorrection lowRow34.mainTest a c d 0| ≤ 1 := by
  exact
    (band_box_34 ha).central_bound low_row_34_valid (by decide +kernel) band_phase_34 ha
      central_check.1

/-- The same computation bounds both central solutions and the
four quantities used by the signed gamma tail on row 34. -/
theorem band_origin_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    let c := lowRow34.bandC (a ^ 2)
    bandOrigin34.Valid lowRow34 a c (-2 * c * lowRow34.bandU (a ^ 2)) := by
  exact
    (band_box_34 ha).origin low_row_34_valid (by decide +kernel) band_phase_34 ha central_check.2

end PseudoPrime.PrimeTestBounds.MillerRabin
