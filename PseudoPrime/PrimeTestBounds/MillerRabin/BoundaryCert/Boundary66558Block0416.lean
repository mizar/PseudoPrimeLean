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
/-- Exact signed convolution for coefficient 66558 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 492723169761880276152251140850248 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 208, 309⟩, ⟨1, 208, 308⟩, ⟨127, 209, 308⟩, ⟨1, 209, 307⟩,
      ⟨127, 210, 307⟩, ⟨1, 210, 306⟩, ⟨127, 211, 306⟩, ⟨1, 211, 305⟩,
      ⟨127, 212, 305⟩, ⟨1, 212, 304⟩, ⟨127, 213, 304⟩, ⟨1, 213, 303⟩,
      ⟨127, 214, 303⟩, ⟨1, 214, 302⟩, ⟨127, 215, 302⟩, ⟨1, 215, 301⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
