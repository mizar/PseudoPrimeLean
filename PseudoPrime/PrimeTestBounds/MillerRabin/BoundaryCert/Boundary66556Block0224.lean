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
/-- Exact signed convolution for coefficient 66556 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 368001924814210222753968679630 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 112, 405⟩, ⟨3, 112, 404⟩, ⟨125, 113, 404⟩, ⟨3, 113, 403⟩,
      ⟨125, 114, 403⟩, ⟨3, 114, 402⟩, ⟨125, 115, 402⟩, ⟨3, 115, 401⟩,
      ⟨125, 116, 401⟩, ⟨3, 116, 400⟩, ⟨125, 117, 400⟩, ⟨3, 117, 399⟩,
      ⟨125, 118, 399⟩, ⟨3, 118, 398⟩, ⟨125, 119, 398⟩, ⟨3, 119, 397⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
