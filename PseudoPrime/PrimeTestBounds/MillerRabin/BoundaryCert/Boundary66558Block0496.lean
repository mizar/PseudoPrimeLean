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
/-- Exact signed convolution for coefficient 66558 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 750908410086819117920020423586220 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 248, 269⟩, ⟨1, 248, 268⟩, ⟨127, 249, 268⟩, ⟨1, 249, 267⟩,
      ⟨127, 250, 267⟩, ⟨1, 250, 266⟩, ⟨127, 251, 266⟩, ⟨1, 251, 265⟩,
      ⟨127, 252, 265⟩, ⟨1, 252, 264⟩, ⟨127, 253, 264⟩, ⟨1, 253, 263⟩,
      ⟨127, 254, 263⟩, ⟨1, 254, 262⟩, ⟨127, 255, 262⟩, ⟨1, 255, 261⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
