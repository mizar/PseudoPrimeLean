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
/-- Exact signed convolution for coefficient 66559 on indices 55424 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_432 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 21784118447511198240781467720 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 432, 85⟩, ⟨128, 433, 84⟩, ⟨128, 434, 83⟩, ⟨128, 435, 82⟩,
      ⟨128, 436, 81⟩, ⟨128, 437, 80⟩, ⟨128, 438, 79⟩, ⟨128, 439, 78⟩,
      ⟨128, 440, 77⟩, ⟨128, 441, 76⟩, ⟨128, 442, 75⟩, ⟨128, 443, 74⟩,
      ⟨128, 444, 73⟩, ⟨128, 445, 72⟩, ⟨128, 446, 71⟩, ⟨128, 447, 70⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
