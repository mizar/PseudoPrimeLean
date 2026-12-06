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
/-- Exact signed convolution for coefficient 66559 on indices 20608 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_160 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66559 - (20608 + i) + 1)) = 70292252701707677286653168026760 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 160, 357⟩, ⟨128, 161, 356⟩, ⟨128, 162, 355⟩, ⟨128, 163, 354⟩,
      ⟨128, 164, 353⟩, ⟨128, 165, 352⟩, ⟨128, 166, 351⟩, ⟨128, 167, 350⟩,
      ⟨128, 168, 349⟩, ⟨128, 169, 348⟩, ⟨128, 170, 347⟩, ⟨128, 171, 346⟩,
      ⟨128, 172, 345⟩, ⟨128, 173, 344⟩, ⟨128, 174, 343⟩, ⟨128, 175, 342⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
