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
/-- Exact signed convolution for coefficient 66557 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 9112172660476224420866567891 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 80, 437⟩, ⟨2, 80, 436⟩, ⟨126, 81, 436⟩, ⟨2, 81, 435⟩,
      ⟨126, 82, 435⟩, ⟨2, 82, 434⟩, ⟨126, 83, 434⟩, ⟨2, 83, 433⟩,
      ⟨126, 84, 433⟩, ⟨2, 84, 432⟩, ⟨126, 85, 432⟩, ⟨2, 85, 431⟩,
      ⟨126, 86, 431⟩, ⟨2, 86, 430⟩, ⟨126, 87, 430⟩, ⟨2, 87, 429⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
