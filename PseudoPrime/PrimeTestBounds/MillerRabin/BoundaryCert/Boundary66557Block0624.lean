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
/-- Exact signed convolution for coefficient 66557 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 382904527907826270552008123328311 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 312, 205⟩, ⟨2, 312, 204⟩, ⟨126, 313, 204⟩, ⟨2, 313, 203⟩,
      ⟨126, 314, 203⟩, ⟨2, 314, 202⟩, ⟨126, 315, 202⟩, ⟨2, 315, 201⟩,
      ⟨126, 316, 201⟩, ⟨2, 316, 200⟩, ⟨126, 317, 200⟩, ⟨2, 317, 199⟩,
      ⟨126, 318, 199⟩, ⟨2, 318, 198⟩, ⟨126, 319, 198⟩, ⟨2, 319, 197⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
