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
/-- Exact signed convolution for coefficient 66556 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 396375051771685074646918558 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 16, 501⟩, ⟨3, 16, 500⟩, ⟨125, 17, 500⟩, ⟨3, 17, 499⟩,
      ⟨125, 18, 499⟩, ⟨3, 18, 498⟩, ⟨125, 19, 498⟩, ⟨3, 19, 497⟩,
      ⟨125, 20, 497⟩, ⟨3, 20, 496⟩, ⟨125, 21, 496⟩, ⟨3, 21, 495⟩,
      ⟨125, 22, 495⟩, ⟨3, 22, 494⟩, ⟨125, 23, 494⟩, ⟨3, 23, 493⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
