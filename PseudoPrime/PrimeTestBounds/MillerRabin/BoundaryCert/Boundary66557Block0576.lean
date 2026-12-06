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
/-- Exact signed convolution for coefficient 66557 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66557 - (36992 + i) + 1)) = 619827195115985169975517630351536 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 288, 229⟩, ⟨2, 288, 228⟩, ⟨126, 289, 228⟩, ⟨2, 289, 227⟩,
      ⟨126, 290, 227⟩, ⟨2, 290, 226⟩, ⟨126, 291, 226⟩, ⟨2, 291, 225⟩,
      ⟨126, 292, 225⟩, ⟨2, 292, 224⟩, ⟨126, 293, 224⟩, ⟨2, 293, 223⟩,
      ⟨126, 294, 223⟩, ⟨2, 294, 222⟩, ⟨126, 295, 222⟩, ⟨2, 295, 221⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
