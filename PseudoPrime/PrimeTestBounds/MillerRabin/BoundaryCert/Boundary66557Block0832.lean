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
/-- Exact signed convolution for coefficient 66557 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 98334114289301408826167594979 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 416, 101⟩, ⟨2, 416, 100⟩, ⟨126, 417, 100⟩, ⟨2, 417, 99⟩,
      ⟨126, 418, 99⟩, ⟨2, 418, 98⟩, ⟨126, 419, 98⟩, ⟨2, 419, 97⟩,
      ⟨126, 420, 97⟩, ⟨2, 420, 96⟩, ⟨126, 421, 96⟩, ⟨2, 421, 95⟩,
      ⟨126, 422, 95⟩, ⟨2, 422, 94⟩, ⟨126, 423, 94⟩, ⟨2, 423, 93⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
