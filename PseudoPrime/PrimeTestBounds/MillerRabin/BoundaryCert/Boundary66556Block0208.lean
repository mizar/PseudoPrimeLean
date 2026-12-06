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
/-- Exact signed convolution for coefficient 66556 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -61322104086422307859341639814 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 104, 413⟩, ⟨3, 104, 412⟩, ⟨125, 105, 412⟩, ⟨3, 105, 411⟩,
      ⟨125, 106, 411⟩, ⟨3, 106, 410⟩, ⟨125, 107, 410⟩, ⟨3, 107, 409⟩,
      ⟨125, 108, 409⟩, ⟨3, 108, 408⟩, ⟨125, 109, 408⟩, ⟨3, 109, 407⟩,
      ⟨125, 110, 407⟩, ⟨3, 110, 406⟩, ⟨125, 111, 406⟩, ⟨3, 111, 405⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
