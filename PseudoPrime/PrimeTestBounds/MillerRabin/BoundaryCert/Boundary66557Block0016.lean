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
/-- Exact signed convolution for coefficient 66557 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -387036816905628252438255175 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 8, 509⟩, ⟨2, 8, 508⟩, ⟨126, 9, 508⟩, ⟨2, 9, 507⟩,
      ⟨126, 10, 507⟩, ⟨2, 10, 506⟩, ⟨126, 11, 506⟩, ⟨2, 11, 505⟩,
      ⟨126, 12, 505⟩, ⟨2, 12, 504⟩, ⟨126, 13, 504⟩, ⟨2, 13, 503⟩,
      ⟨126, 14, 503⟩, ⟨2, 14, 502⟩, ⟨126, 15, 502⟩, ⟨2, 15, 501⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
