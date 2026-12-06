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
/-- Exact signed convolution for coefficient 66558 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5885811065771565147533708713751 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 352, 165⟩, ⟨1, 352, 164⟩, ⟨127, 353, 164⟩, ⟨1, 353, 163⟩,
      ⟨127, 354, 163⟩, ⟨1, 354, 162⟩, ⟨127, 355, 162⟩, ⟨1, 355, 161⟩,
      ⟨127, 356, 161⟩, ⟨1, 356, 160⟩, ⟨127, 357, 160⟩, ⟨1, 357, 159⟩,
      ⟨127, 358, 159⟩, ⟨1, 358, 158⟩, ⟨127, 359, 158⟩, ⟨1, 359, 157⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
