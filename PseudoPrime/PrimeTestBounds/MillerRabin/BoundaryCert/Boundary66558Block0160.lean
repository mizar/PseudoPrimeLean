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
/-- Exact signed convolution for coefficient 66558 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 9111727775677711115751544163 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 80, 437⟩, ⟨1, 80, 436⟩, ⟨127, 81, 436⟩, ⟨1, 81, 435⟩,
      ⟨127, 82, 435⟩, ⟨1, 82, 434⟩, ⟨127, 83, 434⟩, ⟨1, 83, 433⟩,
      ⟨127, 84, 433⟩, ⟨1, 84, 432⟩, ⟨127, 85, 432⟩, ⟨1, 85, 431⟩,
      ⟨127, 86, 431⟩, ⟨1, 86, 430⟩, ⟨127, 87, 430⟩, ⟨1, 87, 429⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
