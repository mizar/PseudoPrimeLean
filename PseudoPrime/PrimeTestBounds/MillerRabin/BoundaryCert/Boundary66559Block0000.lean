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
/-- Exact signed convolution for coefficient 66559 on indices 0 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_0 :
    (∑ i ∈ Finset.range 2176, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -197891459218406200163736893 := by
  apply boundary_partition_check_eq
    (rows := [⟨256, 0, 517⟩, ⟨128, 1, 516⟩, ⟨128, 2, 515⟩, ⟨128, 3, 514⟩,
      ⟨128, 4, 513⟩, ⟨128, 5, 512⟩, ⟨128, 6, 511⟩, ⟨128, 7, 510⟩,
      ⟨128, 8, 509⟩, ⟨128, 9, 508⟩, ⟨128, 10, 507⟩, ⟨128, 11, 506⟩,
      ⟨128, 12, 505⟩, ⟨128, 13, 504⟩, ⟨128, 14, 503⟩, ⟨128, 15, 502⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
