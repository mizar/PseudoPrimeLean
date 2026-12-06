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
/-- Exact signed convolution for coefficient 66558 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -8122175902769816778219111816088 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 368, 149⟩, ⟨1, 368, 148⟩, ⟨127, 369, 148⟩, ⟨1, 369, 147⟩,
      ⟨127, 370, 147⟩, ⟨1, 370, 146⟩, ⟨127, 371, 146⟩, ⟨1, 371, 145⟩,
      ⟨127, 372, 145⟩, ⟨1, 372, 144⟩, ⟨127, 373, 144⟩, ⟨1, 373, 143⟩,
      ⟨127, 374, 143⟩, ⟨1, 374, 142⟩, ⟨127, 375, 142⟩, ⟨1, 375, 141⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
