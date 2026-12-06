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
/-- Exact signed convolution for coefficient 66556 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66556 - (1152 + i) + 1)) = -387055715642986910872873406 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 8, 509⟩, ⟨3, 8, 508⟩, ⟨125, 9, 508⟩, ⟨3, 9, 507⟩,
      ⟨125, 10, 507⟩, ⟨3, 10, 506⟩, ⟨125, 11, 506⟩, ⟨3, 11, 505⟩,
      ⟨125, 12, 505⟩, ⟨3, 12, 504⟩, ⟨125, 13, 504⟩, ⟨3, 13, 503⟩,
      ⟨125, 14, 503⟩, ⟨3, 14, 502⟩, ⟨125, 15, 502⟩, ⟨3, 15, 501⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
