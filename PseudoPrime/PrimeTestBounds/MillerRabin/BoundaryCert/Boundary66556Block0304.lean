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
/-- Exact signed convolution for coefficient 66556 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66556 - (19584 + i) + 1)) = -6927677012633966643097708798108 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 152, 365⟩, ⟨3, 152, 364⟩, ⟨125, 153, 364⟩, ⟨3, 153, 363⟩,
      ⟨125, 154, 363⟩, ⟨3, 154, 362⟩, ⟨125, 155, 362⟩, ⟨3, 155, 361⟩,
      ⟨125, 156, 361⟩, ⟨3, 156, 360⟩, ⟨125, 157, 360⟩, ⟨3, 157, 359⟩,
      ⟨125, 158, 359⟩, ⟨3, 158, 358⟩, ⟨125, 159, 358⟩, ⟨3, 159, 357⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
