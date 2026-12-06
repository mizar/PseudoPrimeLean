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
/-- Exact signed convolution for coefficient 66558 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 43736262392018521795255414819360 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 344, 173⟩, ⟨1, 344, 172⟩, ⟨127, 345, 172⟩, ⟨1, 345, 171⟩,
      ⟨127, 346, 171⟩, ⟨1, 346, 170⟩, ⟨127, 347, 170⟩, ⟨1, 347, 169⟩,
      ⟨127, 348, 169⟩, ⟨1, 348, 168⟩, ⟨127, 349, 168⟩, ⟨1, 349, 167⟩,
      ⟨127, 350, 167⟩, ⟨1, 350, 166⟩, ⟨127, 351, 166⟩, ⟨1, 351, 165⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
