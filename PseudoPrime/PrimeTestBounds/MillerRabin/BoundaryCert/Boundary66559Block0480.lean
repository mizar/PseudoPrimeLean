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
/-- Exact signed convolution for coefficient 66559 on indices 61568 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_480 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -329435026298527268632717600 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 480, 37⟩, ⟨128, 481, 36⟩, ⟨128, 482, 35⟩, ⟨128, 483, 34⟩,
      ⟨128, 484, 33⟩, ⟨128, 485, 32⟩, ⟨128, 486, 31⟩, ⟨128, 487, 30⟩,
      ⟨128, 488, 29⟩, ⟨128, 489, 28⟩, ⟨128, 490, 27⟩, ⟨128, 491, 26⟩,
      ⟨128, 492, 25⟩, ⟨128, 493, 24⟩, ⟨128, 494, 23⟩, ⟨128, 495, 22⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
