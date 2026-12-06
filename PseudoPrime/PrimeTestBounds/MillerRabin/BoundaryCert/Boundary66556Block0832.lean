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
/-- Exact signed convolution for coefficient 66556 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 98346680087882350502945808674 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 416, 101⟩, ⟨3, 416, 100⟩, ⟨125, 417, 100⟩, ⟨3, 417, 99⟩,
      ⟨125, 418, 99⟩, ⟨3, 418, 98⟩, ⟨125, 419, 98⟩, ⟨3, 419, 97⟩,
      ⟨125, 420, 97⟩, ⟨3, 420, 96⟩, ⟨125, 421, 96⟩, ⟨3, 421, 95⟩,
      ⟨125, 422, 95⟩, ⟨3, 422, 94⟩, ⟨125, 423, 94⟩, ⟨3, 423, 93⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
