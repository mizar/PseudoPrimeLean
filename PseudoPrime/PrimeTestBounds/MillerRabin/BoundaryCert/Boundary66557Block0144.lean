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
/-- Exact signed convolution for coefficient 66557 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 14396256117223578683807720187 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 72, 445⟩, ⟨2, 72, 444⟩, ⟨126, 73, 444⟩, ⟨2, 73, 443⟩,
      ⟨126, 74, 443⟩, ⟨2, 74, 442⟩, ⟨126, 75, 442⟩, ⟨2, 75, 441⟩,
      ⟨126, 76, 441⟩, ⟨2, 76, 440⟩, ⟨126, 77, 440⟩, ⟨2, 77, 439⟩,
      ⟨126, 78, 439⟩, ⟨2, 78, 438⟩, ⟨126, 79, 438⟩, ⟨2, 79, 437⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
