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
/-- Exact signed convolution for coefficient 66558 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 471880094226112945480485409281323 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 304, 213⟩, ⟨1, 304, 212⟩, ⟨127, 305, 212⟩, ⟨1, 305, 211⟩,
      ⟨127, 306, 211⟩, ⟨1, 306, 210⟩, ⟨127, 307, 210⟩, ⟨1, 307, 209⟩,
      ⟨127, 308, 209⟩, ⟨1, 308, 208⟩, ⟨127, 309, 208⟩, ⟨1, 309, 207⟩,
      ⟨127, 310, 207⟩, ⟨1, 310, 206⟩, ⟨127, 311, 206⟩, ⟨1, 311, 205⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
