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
/-- Exact signed convolution for coefficient 66558 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 191524893351740641049292678410886 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 328, 189⟩, ⟨1, 328, 188⟩, ⟨127, 329, 188⟩, ⟨1, 329, 187⟩,
      ⟨127, 330, 187⟩, ⟨1, 330, 186⟩, ⟨127, 331, 186⟩, ⟨1, 331, 185⟩,
      ⟨127, 332, 185⟩, ⟨1, 332, 184⟩, ⟨127, 333, 184⟩, ⟨1, 333, 183⟩,
      ⟨127, 334, 183⟩, ⟨1, 334, 182⟩, ⟨127, 335, 182⟩, ⟨1, 335, 181⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
