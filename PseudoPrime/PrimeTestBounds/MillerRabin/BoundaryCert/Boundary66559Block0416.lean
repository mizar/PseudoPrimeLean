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
/-- Exact signed convolution for coefficient 66559 on indices 53376 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_416 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 131369534230535512482429814814 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 416, 101⟩, ⟨128, 417, 100⟩, ⟨128, 418, 99⟩, ⟨128, 419, 98⟩,
      ⟨128, 420, 97⟩, ⟨128, 421, 96⟩, ⟨128, 422, 95⟩, ⟨128, 423, 94⟩,
      ⟨128, 424, 93⟩, ⟨128, 425, 92⟩, ⟨128, 426, 91⟩, ⟨128, 427, 90⟩,
      ⟨128, 428, 89⟩, ⟨128, 429, 88⟩, ⟨128, 430, 87⟩, ⟨128, 431, 86⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
