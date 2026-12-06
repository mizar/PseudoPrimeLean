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
/-- Exact signed convolution for coefficient 66556 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66556 - (45184 + i) + 1)) = 5836880713911892558587241860060 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 352, 165⟩, ⟨3, 352, 164⟩, ⟨125, 353, 164⟩, ⟨3, 353, 163⟩,
      ⟨125, 354, 163⟩, ⟨3, 354, 162⟩, ⟨125, 355, 162⟩, ⟨3, 355, 161⟩,
      ⟨125, 356, 161⟩, ⟨3, 356, 160⟩, ⟨125, 357, 160⟩, ⟨3, 357, 159⟩,
      ⟨125, 358, 159⟩, ⟨3, 358, 158⟩, ⟨125, 359, 158⟩, ⟨3, 359, 157⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
