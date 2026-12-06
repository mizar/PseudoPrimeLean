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
/-- Exact signed convolution for coefficient 66558 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 619897700291091610289623805712577 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 288, 229⟩, ⟨1, 288, 228⟩, ⟨127, 289, 228⟩, ⟨1, 289, 227⟩,
      ⟨127, 290, 227⟩, ⟨1, 290, 226⟩, ⟨127, 291, 226⟩, ⟨1, 291, 225⟩,
      ⟨127, 292, 225⟩, ⟨1, 292, 224⟩, ⟨127, 293, 224⟩, ⟨1, 293, 223⟩,
      ⟨127, 294, 223⟩, ⟨1, 294, 222⟩, ⟨127, 295, 222⟩, ⟨1, 295, 221⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
