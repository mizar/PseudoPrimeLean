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
/-- Exact signed convolution for coefficient 66557 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66557 - (5248 + i) + 1)) = 405913889688359964472414713 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 40, 477⟩, ⟨2, 40, 476⟩, ⟨126, 41, 476⟩, ⟨2, 41, 475⟩,
      ⟨126, 42, 475⟩, ⟨2, 42, 474⟩, ⟨126, 43, 474⟩, ⟨2, 43, 473⟩,
      ⟨126, 44, 473⟩, ⟨2, 44, 472⟩, ⟨126, 45, 472⟩, ⟨2, 45, 471⟩,
      ⟨126, 46, 471⟩, ⟨2, 46, 470⟩, ⟨126, 47, 470⟩, ⟨2, 47, 469⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
