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
/-- Exact signed convolution for coefficient 66558 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -730616314077784383461629677 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 464, 53⟩, ⟨1, 464, 52⟩, ⟨127, 465, 52⟩, ⟨1, 465, 51⟩,
      ⟨127, 466, 51⟩, ⟨1, 466, 50⟩, ⟨127, 467, 50⟩, ⟨1, 467, 49⟩,
      ⟨127, 468, 49⟩, ⟨1, 468, 48⟩, ⟨127, 469, 48⟩, ⟨1, 469, 47⟩,
      ⟨127, 470, 47⟩, ⟨1, 470, 46⟩, ⟨127, 471, 46⟩, ⟨1, 471, 45⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
