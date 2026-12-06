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
/-- Exact signed convolution for coefficient 66556 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -397671964884358399275903115 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 504, 13⟩, ⟨3, 504, 12⟩, ⟨125, 505, 12⟩, ⟨3, 505, 11⟩,
      ⟨125, 506, 11⟩, ⟨3, 506, 10⟩, ⟨125, 507, 10⟩, ⟨3, 507, 9⟩,
      ⟨125, 508, 9⟩, ⟨3, 508, 8⟩, ⟨125, 509, 8⟩, ⟨3, 509, 7⟩,
      ⟨125, 510, 7⟩, ⟨3, 510, 6⟩, ⟨125, 511, 6⟩, ⟨3, 511, 5⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
