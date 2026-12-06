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
/-- Exact signed convolution for coefficient 66558 on indices 19584 through 20607.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_304 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (19584 + i + 1) *
      refinedSplineSample (66558 - (19584 + i) + 1)) = -6926983562164208218065023490628 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 152, 365⟩, ⟨1, 152, 364⟩, ⟨127, 153, 364⟩, ⟨1, 153, 363⟩,
      ⟨127, 154, 363⟩, ⟨1, 154, 362⟩, ⟨127, 155, 362⟩, ⟨1, 155, 361⟩,
      ⟨127, 156, 361⟩, ⟨1, 156, 360⟩, ⟨127, 157, 360⟩, ⟨1, 157, 359⟩,
      ⟨127, 158, 359⟩, ⟨1, 158, 358⟩, ⟨127, 159, 358⟩, ⟨1, 159, 357⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
