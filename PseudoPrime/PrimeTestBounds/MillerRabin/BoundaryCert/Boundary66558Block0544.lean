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
/-- Exact signed convolution for coefficient 66558 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66558 - (34944 + i) + 1)) = 719560894106562184619700321699097 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 272, 245⟩, ⟨1, 272, 244⟩, ⟨127, 273, 244⟩, ⟨1, 273, 243⟩,
      ⟨127, 274, 243⟩, ⟨1, 274, 242⟩, ⟨127, 275, 242⟩, ⟨1, 275, 241⟩,
      ⟨127, 276, 241⟩, ⟨1, 276, 240⟩, ⟨127, 277, 240⟩, ⟨1, 277, 239⟩,
      ⟨127, 278, 239⟩, ⟨1, 278, 238⟩, ⟨127, 279, 238⟩, ⟨1, 279, 237⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
