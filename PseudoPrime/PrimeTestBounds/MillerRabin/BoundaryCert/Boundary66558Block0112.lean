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
/-- Exact signed convolution for coefficient 66558 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3816849245889953708220714149 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 56, 461⟩, ⟨1, 56, 460⟩, ⟨127, 57, 460⟩, ⟨1, 57, 459⟩,
      ⟨127, 58, 459⟩, ⟨1, 58, 458⟩, ⟨127, 59, 458⟩, ⟨1, 59, 457⟩,
      ⟨127, 60, 457⟩, ⟨1, 60, 456⟩, ⟨127, 61, 456⟩, ⟨1, 61, 455⟩,
      ⟨127, 62, 455⟩, ⟨1, 62, 454⟩, ⟨127, 63, 454⟩, ⟨1, 63, 453⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
