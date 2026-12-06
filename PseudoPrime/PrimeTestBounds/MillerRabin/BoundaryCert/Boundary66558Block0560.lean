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
/-- Exact signed convolution for coefficient 66558 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66558 - (35968 + i) + 1)) = 676723888385911803844708269825214 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 280, 237⟩, ⟨1, 280, 236⟩, ⟨127, 281, 236⟩, ⟨1, 281, 235⟩,
      ⟨127, 282, 235⟩, ⟨1, 282, 234⟩, ⟨127, 283, 234⟩, ⟨1, 283, 233⟩,
      ⟨127, 284, 233⟩, ⟨1, 284, 232⟩, ⟨127, 285, 232⟩, ⟨1, 285, 231⟩,
      ⟨127, 286, 231⟩, ⟨1, 286, 230⟩, ⟨127, 287, 230⟩, ⟨1, 287, 229⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
