/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPartition
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # A finite convolution block at the spline boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Exact signed convolution for coefficient 66556 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -30779181449675167317077224072 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 408, 109⟩, ⟨3, 408, 108⟩, ⟨125, 409, 108⟩, ⟨3, 409, 107⟩,
      ⟨125, 410, 107⟩, ⟨3, 410, 106⟩, ⟨125, 411, 106⟩, ⟨3, 411, 105⟩,
      ⟨125, 412, 105⟩, ⟨3, 412, 104⟩, ⟨125, 413, 104⟩, ⟨3, 413, 103⟩,
      ⟨125, 414, 103⟩, ⟨3, 414, 102⟩, ⟨125, 415, 102⟩, ⟨3, 415, 101⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
