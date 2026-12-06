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
/-- Exact signed convolution for coefficient 66556 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 719446647532387758288643801344327 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 272, 245⟩, ⟨3, 272, 244⟩, ⟨125, 273, 244⟩, ⟨3, 273, 243⟩,
      ⟨125, 274, 243⟩, ⟨3, 274, 242⟩, ⟨125, 275, 242⟩, ⟨3, 275, 241⟩,
      ⟨125, 276, 241⟩, ⟨3, 276, 240⟩, ⟨125, 277, 240⟩, ⟨3, 277, 239⟩,
      ⟨125, 278, 239⟩, ⟨3, 278, 238⟩, ⟨125, 279, 238⟩, ⟨3, 279, 237⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
