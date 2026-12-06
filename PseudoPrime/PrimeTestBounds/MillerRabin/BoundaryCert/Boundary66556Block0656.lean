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
/-- Exact signed convolution for coefficient 66556 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 191355795319083188901513204889926 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 328, 189⟩, ⟨3, 328, 188⟩, ⟨125, 329, 188⟩, ⟨3, 329, 187⟩,
      ⟨125, 330, 187⟩, ⟨3, 330, 186⟩, ⟨125, 331, 186⟩, ⟨3, 331, 185⟩,
      ⟨125, 332, 185⟩, ⟨3, 332, 184⟩, ⟨125, 333, 184⟩, ⟨3, 333, 183⟩,
      ⟨125, 334, 183⟩, ⟨3, 334, 182⟩, ⟨125, 335, 182⟩, ⟨3, 335, 181⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
