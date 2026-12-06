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
/-- Exact signed convolution for coefficient 66557 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 367984010769845952210888723499 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 112, 405⟩, ⟨2, 112, 404⟩, ⟨126, 113, 404⟩, ⟨2, 113, 403⟩,
      ⟨126, 114, 403⟩, ⟨2, 114, 402⟩, ⟨126, 115, 402⟩, ⟨2, 115, 401⟩,
      ⟨126, 116, 401⟩, ⟨2, 116, 400⟩, ⟨126, 117, 400⟩, ⟨2, 117, 399⟩,
      ⟨126, 118, 399⟩, ⟨2, 118, 398⟩, ⟨126, 119, 398⟩, ⟨2, 119, 397⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
