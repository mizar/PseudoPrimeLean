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
/-- Exact signed convolution for coefficient 66556 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 757152618350770752091801486504266 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 256, 261⟩, ⟨3, 256, 260⟩, ⟨125, 257, 260⟩, ⟨3, 257, 259⟩,
      ⟨125, 258, 259⟩, ⟨3, 258, 258⟩, ⟨125, 259, 258⟩, ⟨3, 259, 257⟩,
      ⟨125, 260, 257⟩, ⟨3, 260, 256⟩, ⟨125, 261, 256⟩, ⟨3, 261, 255⟩,
      ⟨125, 262, 255⟩, ⟨3, 262, 254⟩, ⟨125, 263, 254⟩, ⟨3, 263, 253⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
