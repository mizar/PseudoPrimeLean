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
/-- Exact signed convolution for coefficient 66557 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 492723091377586759880752663809968 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 208, 309⟩, ⟨2, 208, 308⟩, ⟨126, 209, 308⟩, ⟨2, 209, 307⟩,
      ⟨126, 210, 307⟩, ⟨2, 210, 306⟩, ⟨126, 211, 306⟩, ⟨2, 211, 305⟩,
      ⟨126, 212, 305⟩, ⟨2, 212, 304⟩, ⟨126, 213, 304⟩, ⟨2, 213, 303⟩,
      ⟨126, 214, 303⟩, ⟨2, 214, 302⟩, ⟨126, 215, 302⟩, ⟨2, 215, 301⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
