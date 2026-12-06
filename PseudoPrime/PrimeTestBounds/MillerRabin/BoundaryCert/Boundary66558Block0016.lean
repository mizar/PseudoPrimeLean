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
/-- Exact signed convolution for coefficient 66558 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -387017919091106911788186642 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 8, 509⟩, ⟨1, 8, 508⟩, ⟨127, 9, 508⟩, ⟨1, 9, 507⟩,
      ⟨127, 10, 507⟩, ⟨1, 10, 506⟩, ⟨127, 11, 506⟩, ⟨1, 11, 505⟩,
      ⟨127, 12, 505⟩, ⟨1, 12, 504⟩, ⟨127, 13, 504⟩, ⟨1, 13, 503⟩,
      ⟨127, 14, 503⟩, ⟨1, 14, 502⟩, ⟨127, 15, 502⟩, ⟨1, 15, 501⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
