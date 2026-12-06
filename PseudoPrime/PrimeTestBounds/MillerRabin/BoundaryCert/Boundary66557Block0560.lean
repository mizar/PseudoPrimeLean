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
/-- Exact signed convolution for coefficient 66557 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66557 - (35968 + i) + 1)) = 676659468920414122185723280676475 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 280, 237⟩, ⟨2, 280, 236⟩, ⟨126, 281, 236⟩, ⟨2, 281, 235⟩,
      ⟨126, 282, 235⟩, ⟨2, 282, 234⟩, ⟨126, 283, 234⟩, ⟨2, 283, 233⟩,
      ⟨126, 284, 233⟩, ⟨2, 284, 232⟩, ⟨126, 285, 232⟩, ⟨2, 285, 231⟩,
      ⟨126, 286, 231⟩, ⟨2, 286, 230⟩, ⟨126, 287, 230⟩, ⟨2, 287, 229⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
