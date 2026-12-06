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
/-- Exact signed convolution for coefficient 66558 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66558 - (0 + i) + 1)) = 189116797250112248527626273 := by
  apply boundary_partition_check_eq
    (rows := [⟨255, 0, 517⟩, ⟨1, 0, 516⟩, ⟨127, 1, 516⟩, ⟨1, 1, 515⟩,
      ⟨127, 2, 515⟩, ⟨1, 2, 514⟩, ⟨127, 3, 514⟩, ⟨1, 3, 513⟩,
      ⟨127, 4, 513⟩, ⟨1, 4, 512⟩, ⟨127, 5, 512⟩, ⟨1, 5, 511⟩,
      ⟨127, 6, 511⟩, ⟨1, 6, 510⟩, ⟨127, 7, 510⟩, ⟨1, 7, 509⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
