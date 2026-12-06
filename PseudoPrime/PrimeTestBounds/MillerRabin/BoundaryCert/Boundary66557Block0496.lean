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
/-- Exact signed convolution for coefficient 66557 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 750875700327767914342483379340402 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 248, 269⟩, ⟨2, 248, 268⟩, ⟨126, 249, 268⟩, ⟨2, 249, 267⟩,
      ⟨126, 250, 267⟩, ⟨2, 250, 266⟩, ⟨126, 251, 266⟩, ⟨2, 251, 265⟩,
      ⟨126, 252, 265⟩, ⟨2, 252, 264⟩, ⟨126, 253, 264⟩, ⟨2, 253, 263⟩,
      ⟨126, 254, 263⟩, ⟨2, 254, 262⟩, ⟨126, 255, 262⟩, ⟨2, 255, 261⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
