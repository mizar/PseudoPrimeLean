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
/-- Exact signed convolution for coefficient 66556 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 87131221308396333391169653929 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 96, 421⟩, ⟨3, 96, 420⟩, ⟨125, 97, 420⟩, ⟨3, 97, 419⟩,
      ⟨125, 98, 419⟩, ⟨3, 98, 418⟩, ⟨125, 99, 418⟩, ⟨3, 99, 417⟩,
      ⟨125, 100, 417⟩, ⟨3, 100, 416⟩, ⟨125, 101, 416⟩, ⟨3, 101, 415⟩,
      ⟨125, 102, 415⟩, ⟨3, 102, 414⟩, ⟨125, 103, 414⟩, ⟨3, 103, 413⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
