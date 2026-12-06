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
/-- Exact signed convolution for coefficient 66559 on indices 59520 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_464 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = 238387861331587984390001793 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 464, 53⟩, ⟨128, 465, 52⟩, ⟨128, 466, 51⟩, ⟨128, 467, 50⟩,
      ⟨128, 468, 49⟩, ⟨128, 469, 48⟩, ⟨128, 470, 47⟩, ⟨128, 471, 46⟩,
      ⟨128, 472, 45⟩, ⟨128, 473, 44⟩, ⟨128, 474, 43⟩, ⟨128, 475, 42⟩,
      ⟨128, 476, 41⟩, ⟨128, 477, 40⟩, ⟨128, 478, 39⟩, ⟨128, 479, 38⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
