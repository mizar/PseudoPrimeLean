/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTailCells
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPhaseRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # Tail of both signed tests for row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Each of the 390 recursive interval checks projects a suffix state.
set_option maxRecDepth 16000 in
private theorem tail_check :
    bandBox25.tailCheck lowRow25 bandPhase25 1210 389 := by
  decide +kernel

/-- The final 390 closed cells bound the sum of the two absolute
values on row 25 by four hundred-millionths, uniformly on the bracket. -/
theorem band_tail_25 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ)) :
    BandTailBound lowRow25 a := by
  exact (band_box_25 ha).tail_bound low_row_25_valid (by decide +kernel)
    band_phase_25 ha tail_check

end PseudoPrime.PrimeTestBounds.MillerRabin
