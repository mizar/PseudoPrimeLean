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
/-- Exact signed convolution for coefficient 66556 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 972967464748895790292784328 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 472, 45⟩, ⟨3, 472, 44⟩, ⟨125, 473, 44⟩, ⟨3, 473, 43⟩,
      ⟨125, 474, 43⟩, ⟨3, 474, 42⟩, ⟨125, 475, 42⟩, ⟨3, 475, 41⟩,
      ⟨125, 476, 41⟩, ⟨3, 476, 40⟩, ⟨125, 477, 40⟩, ⟨3, 477, 39⟩,
      ⟨125, 478, 39⟩, ⟨3, 478, 38⟩, ⟨125, 479, 38⟩, ⟨3, 479, 37⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
