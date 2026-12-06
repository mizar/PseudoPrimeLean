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
/-- Exact signed convolution for coefficient 66559 on indices 32896 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_256 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1504007797426218312105507578342530 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 256, 261⟩, ⟨128, 257, 260⟩, ⟨128, 258, 259⟩, ⟨128, 259, 258⟩,
      ⟨128, 260, 257⟩, ⟨128, 261, 256⟩, ⟨128, 262, 255⟩, ⟨128, 263, 254⟩,
      ⟨128, 264, 253⟩, ⟨128, 265, 252⟩, ⟨128, 266, 251⟩, ⟨128, 267, 250⟩,
      ⟨128, 268, 249⟩, ⟨128, 269, 248⟩, ⟨128, 270, 247⟩, ⟨128, 271, 246⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
