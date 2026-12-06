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
/-- Exact signed convolution for coefficient 66558 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2241243872695057529396564759949 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 376, 141⟩, ⟨1, 376, 140⟩, ⟨127, 377, 140⟩, ⟨1, 377, 139⟩,
      ⟨127, 378, 139⟩, ⟨1, 378, 138⟩, ⟨127, 379, 138⟩, ⟨1, 379, 137⟩,
      ⟨127, 380, 137⟩, ⟨1, 380, 136⟩, ⟨127, 381, 136⟩, ⟨1, 381, 135⟩,
      ⟨127, 382, 135⟩, ⟨1, 382, 134⟩, ⟨127, 383, 134⟩, ⟨1, 383, 133⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
