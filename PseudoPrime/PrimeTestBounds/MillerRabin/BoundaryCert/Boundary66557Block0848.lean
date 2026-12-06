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
/-- Exact signed convolution for coefficient 66557 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32921925016593528621499669922 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 424, 93⟩, ⟨2, 424, 92⟩, ⟨126, 425, 92⟩, ⟨2, 425, 91⟩,
      ⟨126, 426, 91⟩, ⟨2, 426, 90⟩, ⟨126, 427, 90⟩, ⟨2, 427, 89⟩,
      ⟨126, 428, 89⟩, ⟨2, 428, 88⟩, ⟨126, 429, 88⟩, ⟨2, 429, 87⟩,
      ⟨126, 430, 87⟩, ⟨2, 430, 86⟩, ⟨126, 431, 86⟩, ⟨2, 431, 85⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
