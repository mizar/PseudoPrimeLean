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
/-- Exact signed convolution for coefficient 66558 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 14395553283646014067481605807 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 72, 445⟩, ⟨1, 72, 444⟩, ⟨127, 73, 444⟩, ⟨1, 73, 443⟩,
      ⟨127, 74, 443⟩, ⟨1, 74, 442⟩, ⟨127, 75, 442⟩, ⟨1, 75, 441⟩,
      ⟨127, 76, 441⟩, ⟨1, 76, 440⟩, ⟨127, 77, 440⟩, ⟨1, 77, 439⟩,
      ⟨127, 78, 439⟩, ⟨1, 78, 438⟩, ⟨127, 79, 438⟩, ⟨1, 79, 437⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
