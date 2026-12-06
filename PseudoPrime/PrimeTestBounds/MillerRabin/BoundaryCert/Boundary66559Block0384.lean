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
/-- Exact signed convolution for coefficient 66559 on indices 49280 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_384 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2720458920858927186386232053929 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 384, 133⟩, ⟨128, 385, 132⟩, ⟨128, 386, 131⟩, ⟨128, 387, 130⟩,
      ⟨128, 388, 129⟩, ⟨128, 389, 128⟩, ⟨128, 390, 127⟩, ⟨128, 391, 126⟩,
      ⟨128, 392, 125⟩, ⟨128, 393, 124⟩, ⟨128, 394, 123⟩, ⟨128, 395, 122⟩,
      ⟨128, 396, 121⟩, ⟨128, 397, 120⟩, ⟨128, 398, 119⟩, ⟨128, 399, 118⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
