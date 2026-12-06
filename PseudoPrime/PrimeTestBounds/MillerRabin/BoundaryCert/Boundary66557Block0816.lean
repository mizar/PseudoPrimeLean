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
/-- Exact signed convolution for coefficient 66557 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -30939729870352221253617903850 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 408, 109⟩, ⟨2, 408, 108⟩, ⟨126, 409, 108⟩, ⟨2, 409, 107⟩,
      ⟨126, 410, 107⟩, ⟨2, 410, 106⟩, ⟨126, 411, 106⟩, ⟨2, 411, 105⟩,
      ⟨126, 412, 105⟩, ⟨2, 412, 104⟩, ⟨126, 413, 104⟩, ⟨2, 413, 103⟩,
      ⟨126, 414, 103⟩, ⟨2, 414, 102⟩, ⟨126, 415, 102⟩, ⟨2, 415, 101⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
