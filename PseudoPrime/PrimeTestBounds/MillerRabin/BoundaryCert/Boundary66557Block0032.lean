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
/-- Exact signed convolution for coefficient 66557 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 396355697990783931513622861 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 16, 501⟩, ⟨2, 16, 500⟩, ⟨126, 17, 500⟩, ⟨2, 17, 499⟩,
      ⟨126, 18, 499⟩, ⟨2, 18, 498⟩, ⟨126, 19, 498⟩, ⟨2, 19, 497⟩,
      ⟨126, 20, 497⟩, ⟨2, 20, 496⟩, ⟨126, 21, 496⟩, ⟨2, 21, 495⟩,
      ⟨126, 22, 495⟩, ⟨2, 22, 494⟩, ⟨126, 23, 494⟩, ⟨2, 23, 493⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
