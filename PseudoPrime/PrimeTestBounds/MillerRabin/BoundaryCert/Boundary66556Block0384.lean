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
/-- Exact signed convolution for coefficient 66556 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 311586380730853608588690295332681 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 192, 325⟩, ⟨3, 192, 324⟩, ⟨125, 193, 324⟩, ⟨3, 193, 323⟩,
      ⟨125, 194, 323⟩, ⟨3, 194, 322⟩, ⟨125, 195, 322⟩, ⟨3, 195, 321⟩,
      ⟨125, 196, 321⟩, ⟨3, 196, 320⟩, ⟨125, 197, 320⟩, ⟨3, 197, 319⟩,
      ⟨125, 198, 319⟩, ⟨3, 198, 318⟩, ⟨125, 199, 318⟩, ⟨3, 199, 317⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
