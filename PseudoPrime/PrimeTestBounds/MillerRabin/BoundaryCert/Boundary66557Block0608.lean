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
/-- Exact signed convolution for coefficient 66557 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 471798674611945925822339522045317 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 304, 213⟩, ⟨2, 304, 212⟩, ⟨126, 305, 212⟩, ⟨2, 305, 211⟩,
      ⟨126, 306, 211⟩, ⟨2, 306, 210⟩, ⟨126, 307, 210⟩, ⟨2, 307, 209⟩,
      ⟨126, 308, 209⟩, ⟨2, 308, 208⟩, ⟨126, 309, 208⟩, ⟨2, 309, 207⟩,
      ⟨126, 310, 207⟩, ⟨2, 310, 206⟩, ⟨126, 311, 206⟩, ⟨2, 311, 205⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
