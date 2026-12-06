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
/-- Exact signed convolution for coefficient 66558 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -3709810205482410709992132841585 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 136, 381⟩, ⟨1, 136, 380⟩, ⟨127, 137, 380⟩, ⟨1, 137, 379⟩,
      ⟨127, 138, 379⟩, ⟨1, 138, 378⟩, ⟨127, 139, 378⟩, ⟨1, 139, 377⟩,
      ⟨127, 140, 377⟩, ⟨1, 140, 376⟩, ⟨127, 141, 376⟩, ⟨1, 141, 375⟩,
      ⟨127, 142, 375⟩, ⟨1, 142, 374⟩, ⟨127, 143, 374⟩, ⟨1, 143, 373⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
