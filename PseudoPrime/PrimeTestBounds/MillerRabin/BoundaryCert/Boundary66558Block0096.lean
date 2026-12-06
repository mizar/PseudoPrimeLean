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
/-- Exact signed convolution for coefficient 66558 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -216772002162004388967852446 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 48, 469⟩, ⟨1, 48, 468⟩, ⟨127, 49, 468⟩, ⟨1, 49, 467⟩,
      ⟨127, 50, 467⟩, ⟨1, 50, 466⟩, ⟨127, 51, 466⟩, ⟨1, 51, 465⟩,
      ⟨127, 52, 465⟩, ⟨1, 52, 464⟩, ⟨127, 53, 464⟩, ⟨1, 53, 463⟩,
      ⟨127, 54, 463⟩, ⟨1, 54, 462⟩, ⟨127, 55, 462⟩, ⟨1, 55, 461⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
