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
/-- Exact signed convolution for coefficient 66556 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 746584860423961596717121789340656 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 264, 253⟩, ⟨3, 264, 252⟩, ⟨125, 265, 252⟩, ⟨3, 265, 251⟩,
      ⟨125, 266, 251⟩, ⟨3, 266, 250⟩, ⟨125, 267, 250⟩, ⟨3, 267, 249⟩,
      ⟨125, 268, 249⟩, ⟨3, 268, 248⟩, ⟨125, 269, 248⟩, ⟨3, 269, 247⟩,
      ⟨125, 270, 247⟩, ⟨3, 270, 246⟩, ⟨125, 271, 246⟩, ⟨3, 271, 245⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
