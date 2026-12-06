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
/-- Exact signed convolution for coefficient 66558 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66558 - (8320 + i) + 1)) = -210413882924258912703902449 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 64, 453⟩, ⟨1, 64, 452⟩, ⟨127, 65, 452⟩, ⟨1, 65, 451⟩,
      ⟨127, 66, 451⟩, ⟨1, 66, 450⟩, ⟨127, 67, 450⟩, ⟨1, 67, 449⟩,
      ⟨127, 68, 449⟩, ⟨1, 68, 448⟩, ⟨127, 69, 448⟩, ⟨1, 69, 447⟩,
      ⟨127, 70, 447⟩, ⟨1, 70, 446⟩, ⟨127, 71, 446⟩, ⟨1, 71, 445⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
