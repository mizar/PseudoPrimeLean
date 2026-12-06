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
/-- Exact signed convolution for coefficient 66559 on indices 24704 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_192 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 717684154330297484994004845805357 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 192, 325⟩, ⟨128, 193, 324⟩, ⟨128, 194, 323⟩, ⟨128, 195, 322⟩,
      ⟨128, 196, 321⟩, ⟨128, 197, 320⟩, ⟨128, 198, 319⟩, ⟨128, 199, 318⟩,
      ⟨128, 200, 317⟩, ⟨128, 201, 316⟩, ⟨128, 202, 315⟩, ⟨128, 203, 314⟩,
      ⟨128, 204, 313⟩, ⟨128, 205, 312⟩, ⟨128, 206, 311⟩, ⟨128, 207, 310⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
