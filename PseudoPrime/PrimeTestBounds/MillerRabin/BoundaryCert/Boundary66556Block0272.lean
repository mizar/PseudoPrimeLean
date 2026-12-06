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
/-- Exact signed convolution for coefficient 66556 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -3710178602910758241216791908912 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 136, 381⟩, ⟨3, 136, 380⟩, ⟨125, 137, 380⟩, ⟨3, 137, 379⟩,
      ⟨125, 138, 379⟩, ⟨3, 138, 378⟩, ⟨125, 139, 378⟩, ⟨3, 139, 377⟩,
      ⟨125, 140, 377⟩, ⟨3, 140, 376⟩, ⟨125, 141, 376⟩, ⟨3, 141, 375⟩,
      ⟨125, 142, 375⟩, ⟨3, 142, 374⟩, ⟨125, 143, 374⟩, ⟨3, 143, 373⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
