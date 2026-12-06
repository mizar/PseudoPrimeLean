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
/-- Exact signed convolution for coefficient 66558 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 408810644987123509786218031 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 32, 485⟩, ⟨1, 32, 484⟩, ⟨127, 33, 484⟩, ⟨1, 33, 483⟩,
      ⟨127, 34, 483⟩, ⟨1, 34, 482⟩, ⟨127, 35, 482⟩, ⟨1, 35, 481⟩,
      ⟨127, 36, 481⟩, ⟨1, 36, 480⟩, ⟨127, 37, 480⟩, ⟨1, 37, 479⟩,
      ⟨127, 38, 479⟩, ⟨1, 38, 478⟩, ⟨127, 39, 478⟩, ⟨1, 39, 477⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
