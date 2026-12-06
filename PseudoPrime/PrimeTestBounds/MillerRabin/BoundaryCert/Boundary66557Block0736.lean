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
/-- Exact signed convolution for coefficient 66557 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -8117792197571236858351619396309 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 368, 149⟩, ⟨2, 368, 148⟩, ⟨126, 369, 148⟩, ⟨2, 369, 147⟩,
      ⟨126, 370, 147⟩, ⟨2, 370, 146⟩, ⟨126, 371, 146⟩, ⟨2, 371, 145⟩,
      ⟨126, 372, 145⟩, ⟨2, 372, 144⟩, ⟨126, 373, 144⟩, ⟨2, 373, 143⟩,
      ⟨126, 374, 143⟩, ⟨2, 374, 142⟩, ⟨126, 375, 142⟩, ⟨2, 375, 141⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
