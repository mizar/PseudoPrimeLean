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
/-- Exact signed convolution for coefficient 66556 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 750842984620045893042466919977941 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 248, 269⟩, ⟨3, 248, 268⟩, ⟨125, 249, 268⟩, ⟨3, 249, 267⟩,
      ⟨125, 250, 267⟩, ⟨3, 250, 266⟩, ⟨125, 251, 266⟩, ⟨3, 251, 265⟩,
      ⟨125, 252, 265⟩, ⟨3, 252, 264⟩, ⟨125, 253, 264⟩, ⟨3, 253, 263⟩,
      ⟨125, 254, 263⟩, ⟨3, 254, 262⟩, ⟨125, 255, 262⟩, ⟨3, 255, 261⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
