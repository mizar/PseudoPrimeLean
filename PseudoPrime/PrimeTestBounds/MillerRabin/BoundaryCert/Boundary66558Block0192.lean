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
/-- Exact signed convolution for coefficient 66558 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 87122717854917251808232377275 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 96, 421⟩, ⟨1, 96, 420⟩, ⟨127, 97, 420⟩, ⟨1, 97, 419⟩,
      ⟨127, 98, 419⟩, ⟨1, 98, 418⟩, ⟨127, 99, 418⟩, ⟨1, 99, 417⟩,
      ⟨127, 100, 417⟩, ⟨1, 100, 416⟩, ⟨127, 101, 416⟩, ⟨1, 101, 415⟩,
      ⟨127, 102, 415⟩, ⟨1, 102, 414⟩, ⟨127, 103, 414⟩, ⟨1, 103, 413⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
