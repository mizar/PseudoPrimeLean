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
/-- Exact signed convolution for coefficient 66556 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 406123155742686411264610794625288 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 200, 317⟩, ⟨3, 200, 316⟩, ⟨125, 201, 316⟩, ⟨3, 201, 315⟩,
      ⟨125, 202, 315⟩, ⟨3, 202, 314⟩, ⟨125, 203, 314⟩, ⟨3, 203, 313⟩,
      ⟨125, 204, 313⟩, ⟨3, 204, 312⟩, ⟨125, 205, 312⟩, ⟨3, 205, 311⟩,
      ⟨125, 206, 311⟩, ⟨3, 206, 310⟩, ⟨125, 207, 310⟩, ⟨3, 207, 309⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
