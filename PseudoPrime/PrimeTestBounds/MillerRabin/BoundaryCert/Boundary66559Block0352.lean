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
/-- Exact signed convolution for coefficient 66559 on indices 45184 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_352 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = -2870601110151836497844273023052 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 352, 165⟩, ⟨128, 353, 164⟩, ⟨128, 354, 163⟩, ⟨128, 355, 162⟩,
      ⟨128, 356, 161⟩, ⟨128, 357, 160⟩, ⟨128, 358, 159⟩, ⟨128, 359, 158⟩,
      ⟨128, 360, 157⟩, ⟨128, 361, 156⟩, ⟨128, 362, 155⟩, ⟨128, 363, 154⟩,
      ⟨128, 364, 153⟩, ⟨128, 365, 152⟩, ⟨128, 366, 151⟩, ⟨128, 367, 150⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
