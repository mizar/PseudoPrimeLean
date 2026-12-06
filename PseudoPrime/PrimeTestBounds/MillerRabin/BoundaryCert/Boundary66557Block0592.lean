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
/-- Exact signed convolution for coefficient 66557 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 551082371161276216312654450885199 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 296, 221⟩, ⟨2, 296, 220⟩, ⟨126, 297, 220⟩, ⟨2, 297, 219⟩,
      ⟨126, 298, 219⟩, ⟨2, 298, 218⟩, ⟨126, 299, 218⟩, ⟨2, 299, 217⟩,
      ⟨126, 300, 217⟩, ⟨2, 300, 216⟩, ⟨126, 301, 216⟩, ⟨2, 301, 215⟩,
      ⟨126, 302, 215⟩, ⟨2, 302, 214⟩, ⟨126, 303, 214⟩, ⟨2, 303, 213⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
