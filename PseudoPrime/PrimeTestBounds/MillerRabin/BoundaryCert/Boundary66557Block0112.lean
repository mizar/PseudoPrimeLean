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
/-- Exact signed convolution for coefficient 66557 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3817035612412430650556227373 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 56, 461⟩, ⟨2, 56, 460⟩, ⟨126, 57, 460⟩, ⟨2, 57, 459⟩,
      ⟨126, 58, 459⟩, ⟨2, 58, 458⟩, ⟨126, 59, 458⟩, ⟨2, 59, 457⟩,
      ⟨126, 60, 457⟩, ⟨2, 60, 456⟩, ⟨126, 61, 456⟩, ⟨2, 61, 455⟩,
      ⟨126, 62, 455⟩, ⟨2, 62, 454⟩, ⟨126, 63, 454⟩, ⟨2, 63, 453⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
