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
/-- Exact signed convolution for coefficient 66558 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10132703908644409093615351027 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 440, 77⟩, ⟨1, 440, 76⟩, ⟨127, 441, 76⟩, ⟨1, 441, 75⟩,
      ⟨127, 442, 75⟩, ⟨1, 442, 74⟩, ⟨127, 443, 74⟩, ⟨1, 443, 73⟩,
      ⟨127, 444, 73⟩, ⟨1, 444, 72⟩, ⟨127, 445, 72⟩, ⟨1, 445, 71⟩,
      ⟨127, 446, 71⟩, ⟨1, 446, 70⟩, ⟨127, 447, 70⟩, ⟨1, 447, 69⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
