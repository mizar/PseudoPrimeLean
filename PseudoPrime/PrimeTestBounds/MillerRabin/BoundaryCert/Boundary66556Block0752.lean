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
/-- Exact signed convolution for coefficient 66556 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66556 - (48256 + i) + 1)) = -2230609864440766818413497449947 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 376, 141⟩, ⟨3, 376, 140⟩, ⟨125, 377, 140⟩, ⟨3, 377, 139⟩,
      ⟨125, 378, 139⟩, ⟨3, 378, 138⟩, ⟨125, 379, 138⟩, ⟨3, 379, 137⟩,
      ⟨125, 380, 137⟩, ⟨3, 380, 136⟩, ⟨125, 381, 136⟩, ⟨3, 381, 135⟩,
      ⟨125, 382, 135⟩, ⟨3, 382, 134⟩, ⟨125, 383, 134⟩, ⟨3, 383, 133⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
