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
/-- Exact signed convolution for coefficient 66557 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -164701702852938013840502447 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 488, 29⟩, ⟨2, 488, 28⟩, ⟨126, 489, 28⟩, ⟨2, 489, 27⟩,
      ⟨126, 490, 27⟩, ⟨2, 490, 26⟩, ⟨126, 491, 26⟩, ⟨2, 491, 25⟩,
      ⟨126, 492, 25⟩, ⟨2, 492, 24⟩, ⟨126, 493, 24⟩, ⟨2, 493, 23⟩,
      ⟨126, 494, 23⟩, ⟨2, 494, 22⟩, ⟨126, 495, 22⟩, ⟨2, 495, 21⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
