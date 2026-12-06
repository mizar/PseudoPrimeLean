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
/-- Exact signed convolution for coefficient 66556 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 9112617567021114762989970298 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 80, 437⟩, ⟨3, 80, 436⟩, ⟨125, 81, 436⟩, ⟨3, 81, 435⟩,
      ⟨125, 82, 435⟩, ⟨3, 82, 434⟩, ⟨125, 83, 434⟩, ⟨3, 83, 433⟩,
      ⟨125, 84, 433⟩, ⟨3, 84, 432⟩, ⟨125, 85, 432⟩, ⟨3, 85, 431⟩,
      ⟨125, 86, 431⟩, ⟨3, 86, 430⟩, ⟨125, 87, 430⟩, ⟨3, 87, 429⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
