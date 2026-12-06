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
/-- Exact signed convolution for coefficient 66558 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 367966097492598680897421290003 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 112, 405⟩, ⟨1, 112, 404⟩, ⟨127, 113, 404⟩, ⟨1, 113, 403⟩,
      ⟨127, 114, 403⟩, ⟨1, 114, 402⟩, ⟨127, 115, 402⟩, ⟨1, 115, 401⟩,
      ⟨127, 116, 401⟩, ⟨1, 116, 400⟩, ⟨127, 117, 400⟩, ⟨1, 117, 399⟩,
      ⟨127, 118, 399⟩, ⟨1, 118, 398⟩, ⟨127, 119, 398⟩, ⟨1, 119, 397⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
