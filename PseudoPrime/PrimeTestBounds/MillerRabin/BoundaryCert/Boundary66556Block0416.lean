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
/-- Exact signed convolution for coefficient 66556 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 492723009085560319810712306407202 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 208, 309⟩, ⟨3, 208, 308⟩, ⟨125, 209, 308⟩, ⟨3, 209, 307⟩,
      ⟨125, 210, 307⟩, ⟨3, 210, 306⟩, ⟨125, 211, 306⟩, ⟨3, 211, 305⟩,
      ⟨125, 212, 305⟩, ⟨3, 212, 304⟩, ⟨125, 213, 304⟩, ⟨3, 213, 303⟩,
      ⟨125, 214, 303⟩, ⟨3, 214, 302⟩, ⟨125, 215, 302⟩, ⟨3, 215, 301⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
