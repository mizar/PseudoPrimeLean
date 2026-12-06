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
/-- Exact signed convolution for coefficient 66558 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -164239260003181653930944886 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 480, 37⟩, ⟨1, 480, 36⟩, ⟨127, 481, 36⟩, ⟨1, 481, 35⟩,
      ⟨127, 482, 35⟩, ⟨1, 482, 34⟩, ⟨127, 483, 34⟩, ⟨1, 483, 33⟩,
      ⟨127, 484, 33⟩, ⟨1, 484, 32⟩, ⟨127, 485, 32⟩, ⟨1, 485, 31⟩,
      ⟨127, 486, 31⟩, ⟨1, 486, 30⟩, ⟨127, 487, 30⟩, ⟨1, 487, 29⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
