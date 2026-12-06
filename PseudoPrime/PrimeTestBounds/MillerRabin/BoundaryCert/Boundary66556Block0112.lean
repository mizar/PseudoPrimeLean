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
/-- Exact signed convolution for coefficient 66556 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3817221988026323597025901803 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 56, 461⟩, ⟨3, 56, 460⟩, ⟨125, 57, 460⟩, ⟨3, 57, 459⟩,
      ⟨125, 58, 459⟩, ⟨3, 58, 458⟩, ⟨125, 59, 458⟩, ⟨3, 59, 457⟩,
      ⟨125, 60, 457⟩, ⟨3, 60, 456⟩, ⟨125, 61, 456⟩, ⟨3, 61, 455⟩,
      ⟨125, 62, 455⟩, ⟨3, 62, 454⟩, ⟨125, 63, 454⟩, ⟨3, 63, 453⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
