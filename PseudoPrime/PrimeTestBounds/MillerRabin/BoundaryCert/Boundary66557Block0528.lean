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
/-- Exact signed convolution for coefficient 66557 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66557 - (33920 + i) + 1)) = 746634011629083611986793486571435 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 264, 253⟩, ⟨2, 264, 252⟩, ⟨126, 265, 252⟩, ⟨2, 265, 251⟩,
      ⟨126, 266, 251⟩, ⟨2, 266, 250⟩, ⟨126, 267, 250⟩, ⟨2, 267, 249⟩,
      ⟨126, 268, 249⟩, ⟨2, 268, 248⟩, ⟨126, 269, 248⟩, ⟨2, 269, 247⟩,
      ⟨126, 270, 247⟩, ⟨2, 270, 246⟩, ⟨126, 271, 246⟩, ⟨2, 271, 245⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
