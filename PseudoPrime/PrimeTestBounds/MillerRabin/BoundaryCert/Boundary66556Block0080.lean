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
/-- Exact signed convolution for coefficient 66556 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 405933709810576342368978011 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 40, 477⟩, ⟨3, 40, 476⟩, ⟨125, 41, 476⟩, ⟨3, 41, 475⟩,
      ⟨125, 42, 475⟩, ⟨3, 42, 474⟩, ⟨125, 43, 474⟩, ⟨3, 43, 473⟩,
      ⟨125, 44, 473⟩, ⟨3, 44, 472⟩, ⟨125, 45, 472⟩, ⟨3, 45, 471⟩,
      ⟨125, 46, 471⟩, ⟨3, 46, 470⟩, ⟨125, 47, 470⟩, ⟨3, 47, 469⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
