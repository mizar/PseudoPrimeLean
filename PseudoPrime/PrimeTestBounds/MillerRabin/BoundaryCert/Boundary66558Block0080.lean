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
/-- Exact signed convolution for coefficient 66558 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 405894070533805742896113466 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 40, 477⟩, ⟨1, 40, 476⟩, ⟨127, 41, 476⟩, ⟨1, 41, 475⟩,
      ⟨127, 42, 475⟩, ⟨1, 42, 474⟩, ⟨127, 43, 474⟩, ⟨1, 43, 473⟩,
      ⟨127, 44, 473⟩, ⟨1, 44, 472⟩, ⟨127, 45, 472⟩, ⟨1, 45, 471⟩,
      ⟨127, 46, 471⟩, ⟨1, 46, 470⟩, ⟨127, 47, 470⟩, ⟨1, 47, 469⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
