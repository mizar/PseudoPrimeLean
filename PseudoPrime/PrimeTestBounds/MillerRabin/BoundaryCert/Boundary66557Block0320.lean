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
/-- Exact signed convolution for coefficient 66557 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 13009192993428975948304171010925 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 160, 357⟩, ⟨2, 160, 356⟩, ⟨126, 161, 356⟩, ⟨2, 161, 355⟩,
      ⟨126, 162, 355⟩, ⟨2, 162, 354⟩, ⟨126, 163, 354⟩, ⟨2, 163, 353⟩,
      ⟨126, 164, 353⟩, ⟨2, 164, 352⟩, ⟨126, 165, 352⟩, ⟨2, 165, 351⟩,
      ⟨126, 166, 351⟩, ⟨2, 166, 350⟩, ⟨126, 167, 350⟩, ⟨2, 167, 349⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
