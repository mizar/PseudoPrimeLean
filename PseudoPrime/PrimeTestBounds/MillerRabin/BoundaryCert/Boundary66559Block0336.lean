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
/-- Exact signed convolution for coefficient 66559 on indices 43136 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_336 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 150908048072000572346908314185540 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 336, 181⟩, ⟨128, 337, 180⟩, ⟨128, 338, 179⟩, ⟨128, 339, 178⟩,
      ⟨128, 340, 177⟩, ⟨128, 341, 176⟩, ⟨128, 342, 175⟩, ⟨128, 343, 174⟩,
      ⟨128, 344, 173⟩, ⟨128, 345, 172⟩, ⟨128, 346, 171⟩, ⟨128, 347, 170⟩,
      ⟨128, 348, 169⟩, ⟨128, 349, 168⟩, ⟨128, 350, 167⟩, ⟨128, 351, 166⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
