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
/-- Exact signed convolution for coefficient 66559 on indices 6272 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_48 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 3599901470692009453427855646 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 48, 469⟩, ⟨128, 49, 468⟩, ⟨128, 50, 467⟩, ⟨128, 51, 466⟩,
      ⟨128, 52, 465⟩, ⟨128, 53, 464⟩, ⟨128, 54, 463⟩, ⟨128, 55, 462⟩,
      ⟨128, 56, 461⟩, ⟨128, 57, 460⟩, ⟨128, 58, 459⟩, ⟨128, 59, 458⟩,
      ⟨128, 60, 457⟩, ⟨128, 61, 456⟩, ⟨128, 62, 455⟩, ⟨128, 63, 454⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
