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
/-- Exact signed convolution for coefficient 66557 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 406119885741481593942252578699906 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 200, 317⟩, ⟨2, 200, 316⟩, ⟨126, 201, 316⟩, ⟨2, 201, 315⟩,
      ⟨126, 202, 315⟩, ⟨2, 202, 314⟩, ⟨126, 203, 314⟩, ⟨2, 203, 313⟩,
      ⟨126, 204, 313⟩, ⟨2, 204, 312⟩, ⟨126, 205, 312⟩, ⟨2, 205, 311⟩,
      ⟨126, 206, 311⟩, ⟨2, 206, 310⟩, ⟨126, 207, 310⟩, ⟨2, 207, 309⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
