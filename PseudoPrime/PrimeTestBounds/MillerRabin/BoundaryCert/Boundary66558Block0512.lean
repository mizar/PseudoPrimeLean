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
/-- Exact signed convolution for coefficient 66558 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 757234546157495385368699754806710 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 256, 261⟩, ⟨1, 256, 260⟩, ⟨127, 257, 260⟩, ⟨1, 257, 259⟩,
      ⟨127, 258, 259⟩, ⟨1, 258, 258⟩, ⟨127, 259, 258⟩, ⟨1, 259, 257⟩,
      ⟨127, 260, 257⟩, ⟨1, 260, 256⟩, ⟨127, 261, 256⟩, ⟨1, 261, 255⟩,
      ⟨127, 262, 255⟩, ⟨1, 262, 254⟩, ⟨127, 263, 254⟩, ⟨1, 263, 253⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
