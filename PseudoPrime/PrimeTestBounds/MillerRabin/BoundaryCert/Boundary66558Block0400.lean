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
/-- Exact signed convolution for coefficient 66558 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 406116612423205816784396177752159 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 200, 317⟩, ⟨1, 200, 316⟩, ⟨127, 201, 316⟩, ⟨1, 201, 315⟩,
      ⟨127, 202, 315⟩, ⟨1, 202, 314⟩, ⟨127, 203, 314⟩, ⟨1, 203, 313⟩,
      ⟨127, 204, 313⟩, ⟨1, 204, 312⟩, ⟨127, 205, 312⟩, ⟨1, 205, 311⟩,
      ⟨127, 206, 311⟩, ⟨1, 206, 310⟩, ⟨127, 207, 310⟩, ⟨1, 207, 309⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
