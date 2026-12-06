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
/-- Exact signed convolution for coefficient 66558 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 107054528932461742299667076522652 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 336, 181⟩, ⟨1, 336, 180⟩, ⟨127, 337, 180⟩, ⟨1, 337, 179⟩,
      ⟨127, 338, 179⟩, ⟨1, 338, 178⟩, ⟨127, 339, 178⟩, ⟨1, 339, 177⟩,
      ⟨127, 340, 177⟩, ⟨1, 340, 176⟩, ⟨127, 341, 176⟩, ⟨1, 341, 175⟩,
      ⟨127, 342, 175⟩, ⟨1, 342, 174⟩, ⟨127, 343, 174⟩, ⟨1, 343, 173⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
