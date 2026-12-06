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
/-- Exact signed convolution for coefficient 66557 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 106984977261025101061791618157513 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 336, 181⟩, ⟨2, 336, 180⟩, ⟨126, 337, 180⟩, ⟨2, 337, 179⟩,
      ⟨126, 338, 179⟩, ⟨2, 338, 178⟩, ⟨126, 339, 178⟩, ⟨2, 339, 177⟩,
      ⟨126, 340, 177⟩, ⟨2, 340, 176⟩, ⟨126, 341, 176⟩, ⟨2, 341, 175⟩,
      ⟨126, 342, 175⟩, ⟨2, 342, 174⟩, ⟨126, 343, 174⟩, ⟨2, 343, 173⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
