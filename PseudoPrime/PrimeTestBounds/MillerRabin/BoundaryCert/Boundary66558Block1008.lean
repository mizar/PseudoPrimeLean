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
/-- Exact signed convolution for coefficient 66558 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -398602639281845031581610897 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 504, 13⟩, ⟨1, 504, 12⟩, ⟨127, 505, 12⟩, ⟨1, 505, 11⟩,
      ⟨127, 506, 11⟩, ⟨1, 506, 10⟩, ⟨127, 507, 10⟩, ⟨1, 507, 9⟩,
      ⟨127, 508, 9⟩, ⟨1, 508, 8⟩, ⟨127, 509, 8⟩, ⟨1, 509, 7⟩,
      ⟨127, 510, 7⟩, ⟨1, 510, 6⟩, ⟨127, 511, 6⟩, ⟨1, 511, 5⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
