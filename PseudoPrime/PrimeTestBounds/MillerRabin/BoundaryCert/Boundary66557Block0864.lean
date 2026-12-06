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
/-- Exact signed convolution for coefficient 66557 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 11660081677958020309184991160 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 432, 85⟩, ⟨2, 432, 84⟩, ⟨126, 433, 84⟩, ⟨2, 433, 83⟩,
      ⟨126, 434, 83⟩, ⟨2, 434, 82⟩, ⟨126, 435, 82⟩, ⟨2, 435, 81⟩,
      ⟨126, 436, 81⟩, ⟨2, 436, 80⟩, ⟨126, 437, 80⟩, ⟨2, 437, 79⟩,
      ⟨126, 438, 79⟩, ⟨2, 438, 78⟩, ⟨126, 439, 78⟩, ⟨2, 439, 77⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
