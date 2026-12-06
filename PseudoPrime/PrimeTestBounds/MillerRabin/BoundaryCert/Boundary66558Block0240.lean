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
/-- Exact signed convolution for coefficient 66558 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1561566511905673421723895224781 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 120, 397⟩, ⟨1, 120, 396⟩, ⟨127, 121, 396⟩, ⟨1, 121, 395⟩,
      ⟨127, 122, 395⟩, ⟨1, 122, 394⟩, ⟨127, 123, 394⟩, ⟨1, 123, 393⟩,
      ⟨127, 124, 393⟩, ⟨1, 124, 392⟩, ⟨127, 125, 392⟩, ⟨1, 125, 391⟩,
      ⟨127, 126, 391⟩, ⟨1, 126, 390⟩, ⟨127, 127, 390⟩, ⟨1, 127, 389⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
