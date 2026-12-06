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
/-- Exact signed convolution for coefficient 66557 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 87126969477137853831924045496 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 96, 421⟩, ⟨2, 96, 420⟩, ⟨126, 97, 420⟩, ⟨2, 97, 419⟩,
      ⟨126, 98, 419⟩, ⟨2, 98, 418⟩, ⟨126, 99, 418⟩, ⟨2, 99, 417⟩,
      ⟨126, 100, 417⟩, ⟨2, 100, 416⟩, ⟨126, 101, 416⟩, ⟨2, 101, 415⟩,
      ⟨126, 102, 415⟩, ⟨2, 102, 414⟩, ⟨126, 103, 414⟩, ⟨2, 103, 413⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
