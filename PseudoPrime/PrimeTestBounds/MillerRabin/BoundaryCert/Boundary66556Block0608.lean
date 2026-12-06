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
/-- Exact signed convolution for coefficient 66556 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 471717249132161835646304544902322 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 304, 213⟩, ⟨3, 304, 212⟩, ⟨125, 305, 212⟩, ⟨3, 305, 211⟩,
      ⟨125, 306, 211⟩, ⟨3, 306, 210⟩, ⟨125, 307, 210⟩, ⟨3, 307, 209⟩,
      ⟨125, 308, 209⟩, ⟨3, 308, 208⟩, ⟨125, 309, 208⟩, ⟨3, 309, 207⟩,
      ⟨125, 310, 207⟩, ⟨3, 310, 206⟩, ⟨125, 311, 206⟩, ⟨3, 311, 205⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
