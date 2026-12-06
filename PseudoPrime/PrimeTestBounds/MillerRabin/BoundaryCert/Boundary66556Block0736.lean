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
/-- Exact signed convolution for coefficient 66556 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -8113403295236914645702238991239 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 368, 149⟩, ⟨3, 368, 148⟩, ⟨125, 369, 148⟩, ⟨3, 369, 147⟩,
      ⟨125, 370, 147⟩, ⟨3, 370, 146⟩, ⟨125, 371, 146⟩, ⟨3, 371, 145⟩,
      ⟨125, 372, 145⟩, ⟨3, 372, 144⟩, ⟨125, 373, 144⟩, ⟨3, 373, 143⟩,
      ⟨125, 374, 143⟩, ⟨3, 374, 142⟩, ⟨125, 375, 142⟩, ⟨3, 375, 141⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
