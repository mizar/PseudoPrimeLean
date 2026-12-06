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
/-- Exact signed convolution for coefficient 66558 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 635354870630687724101929033734643 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 224, 293⟩, ⟨1, 224, 292⟩, ⟨127, 225, 292⟩, ⟨1, 225, 291⟩,
      ⟨127, 226, 291⟩, ⟨1, 226, 290⟩, ⟨127, 227, 290⟩, ⟨1, 227, 289⟩,
      ⟨127, 228, 289⟩, ⟨1, 228, 288⟩, ⟨127, 229, 288⟩, ⟨1, 229, 287⟩,
      ⟨127, 230, 287⟩, ⟨1, 230, 286⟩, ⟨127, 231, 286⟩, ⟨1, 231, 285⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
