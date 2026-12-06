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
/-- Exact signed convolution for coefficient 66559 on indices 12416 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_96 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 25805348096944905444291770621 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 96, 421⟩, ⟨128, 97, 420⟩, ⟨128, 98, 419⟩, ⟨128, 99, 418⟩,
      ⟨128, 100, 417⟩, ⟨128, 101, 416⟩, ⟨128, 102, 415⟩, ⟨128, 103, 414⟩,
      ⟨128, 104, 413⟩, ⟨128, 105, 412⟩, ⟨128, 106, 411⟩, ⟨128, 107, 410⟩,
      ⟨128, 108, 409⟩, ⟨128, 109, 408⟩, ⟨128, 110, 407⟩, ⟨128, 111, 406⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
