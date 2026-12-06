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
/-- Exact signed convolution for coefficient 66556 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66556 - (20608 + i) + 1)) = 13009794930654543077811548974965 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 160, 357⟩, ⟨3, 160, 356⟩, ⟨125, 161, 356⟩, ⟨3, 161, 355⟩,
      ⟨125, 162, 355⟩, ⟨3, 162, 354⟩, ⟨125, 163, 354⟩, ⟨3, 163, 353⟩,
      ⟨125, 164, 353⟩, ⟨3, 164, 352⟩, ⟨125, 165, 352⟩, ⟨3, 165, 351⟩,
      ⟨125, 166, 351⟩, ⟨3, 166, 350⟩, ⟨125, 167, 350⟩, ⟨3, 167, 349⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
