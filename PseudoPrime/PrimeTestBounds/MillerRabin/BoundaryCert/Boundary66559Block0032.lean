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
/-- Exact signed convolution for coefficient 66559 on indices 4224 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_32 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 814664936615249439392708419 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 32, 485⟩, ⟨128, 33, 484⟩, ⟨128, 34, 483⟩, ⟨128, 35, 482⟩,
      ⟨128, 36, 481⟩, ⟨128, 37, 480⟩, ⟨128, 38, 479⟩, ⟨128, 39, 478⟩,
      ⟨128, 40, 477⟩, ⟨128, 41, 476⟩, ⟨128, 42, 475⟩, ⟨128, 43, 474⟩,
      ⟨128, 44, 473⟩, ⟨128, 45, 472⟩, ⟨128, 46, 471⟩, ⟨128, 47, 470⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
