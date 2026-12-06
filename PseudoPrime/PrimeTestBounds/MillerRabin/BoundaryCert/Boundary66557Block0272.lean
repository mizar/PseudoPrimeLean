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
/-- Exact signed convolution for coefficient 66557 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -3709994397715411212420543075946 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 136, 381⟩, ⟨2, 136, 380⟩, ⟨126, 137, 380⟩, ⟨2, 137, 379⟩,
      ⟨126, 138, 379⟩, ⟨2, 138, 378⟩, ⟨126, 139, 378⟩, ⟨2, 139, 377⟩,
      ⟨126, 140, 377⟩, ⟨2, 140, 376⟩, ⟨126, 141, 376⟩, ⟨2, 141, 375⟩,
      ⟨126, 142, 375⟩, ⟨2, 142, 374⟩, ⟨126, 143, 374⟩, ⟨2, 143, 373⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
