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
/-- Exact signed convolution for coefficient 66559 on indices 39040 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_304 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 855040078909268680342662473027375 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 304, 213⟩, ⟨128, 305, 212⟩, ⟨128, 306, 211⟩, ⟨128, 307, 210⟩,
      ⟨128, 308, 209⟩, ⟨128, 309, 208⟩, ⟨128, 310, 207⟩, ⟨128, 311, 206⟩,
      ⟨128, 312, 205⟩, ⟨128, 313, 204⟩, ⟨128, 314, 203⟩, ⟨128, 315, 202⟩,
      ⟨128, 316, 201⟩, ⟨128, 317, 200⟩, ⟨128, 318, 199⟩, ⟨128, 319, 198⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
