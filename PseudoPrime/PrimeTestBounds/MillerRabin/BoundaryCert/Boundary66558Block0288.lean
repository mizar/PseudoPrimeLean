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
/-- Exact signed convolution for coefficient 66558 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66558 - (18560 + i) + 1)) = -9169431901286628822157911766067 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 144, 373⟩, ⟨1, 144, 372⟩, ⟨127, 145, 372⟩, ⟨1, 145, 371⟩,
      ⟨127, 146, 371⟩, ⟨1, 146, 370⟩, ⟨127, 147, 370⟩, ⟨1, 147, 369⟩,
      ⟨127, 148, 369⟩, ⟨1, 148, 368⟩, ⟨127, 149, 368⟩, ⟨1, 149, 367⟩,
      ⟨127, 150, 367⟩, ⟨1, 150, 366⟩, ⟨127, 151, 366⟩, ⟨1, 151, 365⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
