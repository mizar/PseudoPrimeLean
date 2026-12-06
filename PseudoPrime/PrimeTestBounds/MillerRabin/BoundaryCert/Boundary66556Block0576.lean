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
/-- Exact signed convolution for coefficient 66556 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 619756685534548793687303465648105 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 288, 229⟩, ⟨3, 288, 228⟩, ⟨125, 289, 228⟩, ⟨3, 289, 227⟩,
      ⟨125, 290, 227⟩, ⟨3, 290, 226⟩, ⟨125, 291, 226⟩, ⟨3, 291, 225⟩,
      ⟨125, 292, 225⟩, ⟨3, 292, 224⟩, ⟨125, 293, 224⟩, ⟨3, 293, 223⟩,
      ⟨125, 294, 223⟩, ⟨3, 294, 222⟩, ⟨125, 295, 222⟩, ⟨3, 295, 221⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
