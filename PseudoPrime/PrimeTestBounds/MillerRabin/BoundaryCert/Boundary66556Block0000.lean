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
/-- Exact signed convolution for coefficient 66556 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 189135267954292951490779266 := by
  apply boundary_partition_check_eq
    (rows := [⟨253, 0, 517⟩, ⟨3, 0, 516⟩, ⟨125, 1, 516⟩, ⟨3, 1, 515⟩,
      ⟨125, 2, 515⟩, ⟨3, 2, 514⟩, ⟨125, 3, 514⟩, ⟨3, 3, 513⟩,
      ⟨125, 4, 513⟩, ⟨3, 4, 512⟩, ⟨125, 5, 512⟩, ⟨3, 5, 511⟩,
      ⟨125, 6, 511⟩, ⟨3, 6, 510⟩, ⟨125, 7, 510⟩, ⟨3, 7, 509⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
