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
/-- Exact signed convolution for coefficient 66557 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 757193585236387246097098939622363 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 256, 261⟩, ⟨2, 256, 260⟩, ⟨126, 257, 260⟩, ⟨2, 257, 259⟩,
      ⟨126, 258, 259⟩, ⟨2, 258, 258⟩, ⟨126, 259, 258⟩, ⟨2, 259, 257⟩,
      ⟨126, 260, 257⟩, ⟨2, 260, 256⟩, ⟨126, 261, 256⟩, ⟨2, 261, 255⟩,
      ⟨126, 262, 255⟩, ⟨2, 262, 254⟩, ⟨126, 263, 254⟩, ⟨2, 263, 253⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
