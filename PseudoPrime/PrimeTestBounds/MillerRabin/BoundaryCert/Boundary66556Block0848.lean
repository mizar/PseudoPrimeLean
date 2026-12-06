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
/-- Exact signed convolution for coefficient 66556 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32852346793177190444161511347 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 424, 93⟩, ⟨3, 424, 92⟩, ⟨125, 425, 92⟩, ⟨3, 425, 91⟩,
      ⟨125, 426, 91⟩, ⟨3, 426, 90⟩, ⟨125, 427, 90⟩, ⟨3, 427, 89⟩,
      ⟨125, 428, 89⟩, ⟨3, 428, 88⟩, ⟨125, 429, 88⟩, ⟨3, 429, 87⟩,
      ⟨125, 430, 87⟩, ⟨3, 430, 86⟩, ⟨125, 431, 86⟩, ⟨3, 431, 85⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
