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
/-- Exact signed convolution for coefficient 66558 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 746683156925348912705016507233283 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 264, 253⟩, ⟨1, 264, 252⟩, ⟨127, 265, 252⟩, ⟨1, 265, 251⟩,
      ⟨127, 266, 251⟩, ⟨1, 266, 250⟩, ⟨127, 267, 250⟩, ⟨1, 267, 249⟩,
      ⟨127, 268, 249⟩, ⟨1, 268, 248⟩, ⟨127, 269, 248⟩, ⟨1, 269, 247⟩,
      ⟨127, 270, 247⟩, ⟨1, 270, 246⟩, ⟨127, 271, 246⟩, ⟨1, 271, 245⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
