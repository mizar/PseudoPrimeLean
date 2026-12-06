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
/-- Exact signed convolution for coefficient 66559 on indices 34944 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_272 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1396406311470149318584542698870398 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 272, 245⟩, ⟨128, 273, 244⟩, ⟨128, 274, 243⟩, ⟨128, 275, 242⟩,
      ⟨128, 276, 241⟩, ⟨128, 277, 240⟩, ⟨128, 278, 239⟩, ⟨128, 279, 238⟩,
      ⟨128, 280, 237⟩, ⟨128, 281, 236⟩, ⟨128, 282, 235⟩, ⟨128, 283, 234⟩,
      ⟨128, 284, 233⟩, ⟨128, 285, 232⟩, ⟨128, 286, 231⟩, ⟨128, 287, 230⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
