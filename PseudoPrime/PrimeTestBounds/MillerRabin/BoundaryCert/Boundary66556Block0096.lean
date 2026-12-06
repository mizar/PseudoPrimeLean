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
/-- Exact signed convolution for coefficient 66556 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -216793172504353805722416973 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 48, 469⟩, ⟨3, 48, 468⟩, ⟨125, 49, 468⟩, ⟨3, 49, 467⟩,
      ⟨125, 50, 467⟩, ⟨3, 50, 466⟩, ⟨125, 51, 466⟩, ⟨3, 51, 465⟩,
      ⟨125, 52, 465⟩, ⟨3, 52, 464⟩, ⟨125, 53, 464⟩, ⟨3, 53, 463⟩,
      ⟨125, 54, 463⟩, ⟨3, 54, 462⟩, ⟨125, 55, 462⟩, ⟨3, 55, 461⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
