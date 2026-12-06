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
/-- Exact signed convolution for coefficient 66559 on indices 28800 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_224 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1324255126787168019359797623865114 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 224, 293⟩, ⟨128, 225, 292⟩, ⟨128, 226, 291⟩, ⟨128, 227, 290⟩,
      ⟨128, 228, 289⟩, ⟨128, 229, 288⟩, ⟨128, 230, 287⟩, ⟨128, 231, 286⟩,
      ⟨128, 232, 285⟩, ⟨128, 233, 284⟩, ⟨128, 234, 283⟩, ⟨128, 235, 282⟩,
      ⟨128, 236, 281⟩, ⟨128, 237, 280⟩, ⟨128, 238, 279⟩, ⟨128, 239, 278⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
