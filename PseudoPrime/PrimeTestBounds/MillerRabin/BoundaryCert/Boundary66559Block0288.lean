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
/-- Exact signed convolution for coefficient 66559 on indices 36992 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_288 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 1171202245868071951580519309008250 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 288, 229⟩, ⟨128, 289, 228⟩, ⟨128, 290, 227⟩, ⟨128, 291, 226⟩,
      ⟨128, 292, 225⟩, ⟨128, 293, 224⟩, ⟨128, 294, 223⟩, ⟨128, 295, 222⟩,
      ⟨128, 296, 221⟩, ⟨128, 297, 220⟩, ⟨128, 298, 219⟩, ⟨128, 299, 218⟩,
      ⟨128, 300, 217⟩, ⟨128, 301, 216⟩, ⟨128, 302, 215⟩, ⟨128, 303, 214⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
