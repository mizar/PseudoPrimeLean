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
/-- Exact signed convolution for coefficient 66556 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1293125268866531957203182745903 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 392, 125⟩, ⟨3, 392, 124⟩, ⟨125, 393, 124⟩, ⟨3, 393, 123⟩,
      ⟨125, 394, 123⟩, ⟨3, 394, 122⟩, ⟨125, 395, 122⟩, ⟨3, 395, 121⟩,
      ⟨125, 396, 121⟩, ⟨3, 396, 120⟩, ⟨125, 397, 120⟩, ⟨3, 397, 119⟩,
      ⟨125, 398, 119⟩, ⟨3, 398, 118⟩, ⟨125, 399, 118⟩, ⟨3, 399, 117⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
