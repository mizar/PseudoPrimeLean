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
/-- Exact signed convolution for coefficient 66557 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 311581195939931016052420719618090 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 192, 325⟩, ⟨2, 192, 324⟩, ⟨126, 193, 324⟩, ⟨2, 193, 323⟩,
      ⟨126, 194, 323⟩, ⟨2, 194, 322⟩, ⟨126, 195, 322⟩, ⟨2, 195, 321⟩,
      ⟨126, 196, 321⟩, ⟨2, 196, 320⟩, ⟨126, 197, 320⟩, ⟨2, 197, 319⟩,
      ⟨126, 198, 319⟩, ⟨2, 198, 318⟩, ⟨126, 199, 318⟩, ⟨2, 199, 317⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
