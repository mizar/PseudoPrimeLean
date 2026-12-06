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
/-- Exact signed convolution for coefficient 66559 on indices 47232 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_368 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10373118423653738821081371588459 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 368, 149⟩, ⟨128, 369, 148⟩, ⟨128, 370, 147⟩, ⟨128, 371, 146⟩,
      ⟨128, 372, 145⟩, ⟨128, 373, 144⟩, ⟨128, 374, 143⟩, ⟨128, 375, 142⟩,
      ⟨128, 376, 141⟩, ⟨128, 377, 140⟩, ⟨128, 378, 139⟩, ⟨128, 379, 138⟩,
      ⟨128, 380, 137⟩, ⟨128, 381, 136⟩, ⟨128, 382, 135⟩, ⟨128, 383, 134⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
