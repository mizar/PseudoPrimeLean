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
/-- Exact signed convolution for coefficient 66557 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -61319108692715320054083849710 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 104, 413⟩, ⟨2, 104, 412⟩, ⟨126, 105, 412⟩, ⟨2, 105, 411⟩,
      ⟨126, 106, 411⟩, ⟨2, 106, 410⟩, ⟨126, 107, 410⟩, ⟨2, 107, 409⟩,
      ⟨126, 108, 409⟩, ⟨2, 108, 408⟩, ⟨126, 109, 408⟩, ⟨2, 109, 407⟩,
      ⟨126, 110, 407⟩, ⟨2, 110, 406⟩, ⟨126, 111, 406⟩, ⟨2, 111, 405⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
