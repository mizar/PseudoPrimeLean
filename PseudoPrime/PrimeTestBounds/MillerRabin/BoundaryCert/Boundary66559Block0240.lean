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
/-- Exact signed convolution for coefficient 66559 on indices 30848 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_240 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1478857265721452364792849999070192 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 240, 277⟩, ⟨128, 241, 276⟩, ⟨128, 242, 275⟩, ⟨128, 243, 274⟩,
      ⟨128, 244, 273⟩, ⟨128, 245, 272⟩, ⟨128, 246, 271⟩, ⟨128, 247, 270⟩,
      ⟨128, 248, 269⟩, ⟨128, 249, 268⟩, ⟨128, 250, 267⟩, ⟨128, 251, 266⟩,
      ⟨128, 252, 265⟩, ⟨128, 253, 264⟩, ⟨128, 254, 263⟩, ⟨128, 255, 262⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
