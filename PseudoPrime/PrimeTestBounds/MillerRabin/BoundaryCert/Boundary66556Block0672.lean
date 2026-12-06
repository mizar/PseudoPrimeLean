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
/-- Exact signed convolution for coefficient 66556 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 106915441914139370427065528755172 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 336, 181⟩, ⟨3, 336, 180⟩, ⟨125, 337, 180⟩, ⟨3, 337, 179⟩,
      ⟨125, 338, 179⟩, ⟨3, 338, 178⟩, ⟨125, 339, 178⟩, ⟨3, 339, 177⟩,
      ⟨125, 340, 177⟩, ⟨3, 340, 176⟩, ⟨125, 341, 176⟩, ⟨3, 341, 175⟩,
      ⟨125, 342, 175⟩, ⟨3, 342, 174⟩, ⟨125, 343, 174⟩, ⟨3, 343, 173⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
