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
/-- Exact signed convolution for coefficient 66559 on indices 2176 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_16 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = -70480186400759723411142009 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 16, 501⟩, ⟨128, 17, 500⟩, ⟨128, 18, 499⟩, ⟨128, 19, 498⟩,
      ⟨128, 20, 497⟩, ⟨128, 21, 496⟩, ⟨128, 22, 495⟩, ⟨128, 23, 494⟩,
      ⟨128, 24, 493⟩, ⟨128, 25, 492⟩, ⟨128, 26, 491⟩, ⟨128, 27, 490⟩,
      ⟨128, 28, 489⟩, ⟨128, 29, 488⟩, ⟨128, 30, 487⟩, ⟨128, 31, 486⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
