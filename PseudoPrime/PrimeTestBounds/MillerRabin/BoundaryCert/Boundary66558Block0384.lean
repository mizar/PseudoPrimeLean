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
/-- Exact signed convolution for coefficient 66558 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 311576008543809396138744577906587 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 192, 325⟩, ⟨1, 192, 324⟩, ⟨127, 193, 324⟩, ⟨1, 193, 323⟩,
      ⟨127, 194, 323⟩, ⟨1, 194, 322⟩, ⟨127, 195, 322⟩, ⟨1, 195, 321⟩,
      ⟨127, 196, 321⟩, ⟨1, 196, 320⟩, ⟨127, 197, 320⟩, ⟨1, 197, 319⟩,
      ⟨127, 198, 319⟩, ⟨1, 198, 318⟩, ⟨127, 199, 318⟩, ⟨1, 199, 317⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
