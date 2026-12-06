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
/-- Exact signed convolution for coefficient 66557 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66557 - (34944 + i) + 1)) = 719503773709807338831195226812601 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 272, 245⟩, ⟨2, 272, 244⟩, ⟨126, 273, 244⟩, ⟨2, 273, 243⟩,
      ⟨126, 274, 243⟩, ⟨2, 274, 242⟩, ⟨126, 275, 242⟩, ⟨2, 275, 241⟩,
      ⟨126, 276, 241⟩, ⟨2, 276, 240⟩, ⟨126, 277, 240⟩, ⟨2, 277, 239⟩,
      ⟨126, 278, 239⟩, ⟨2, 278, 238⟩, ⟨126, 279, 238⟩, ⟨2, 279, 237⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
