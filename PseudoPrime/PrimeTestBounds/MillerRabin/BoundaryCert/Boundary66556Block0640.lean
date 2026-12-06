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
/-- Exact signed convolution for coefficient 66556 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 286997480410711504963105414832592 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 320, 197⟩, ⟨3, 320, 196⟩, ⟨125, 321, 196⟩, ⟨3, 321, 195⟩,
      ⟨125, 322, 195⟩, ⟨3, 322, 194⟩, ⟨125, 323, 194⟩, ⟨3, 323, 193⟩,
      ⟨125, 324, 193⟩, ⟨3, 324, 192⟩, ⟨125, 325, 192⟩, ⟨3, 325, 191⟩,
      ⟨125, 326, 191⟩, ⟨3, 326, 190⟩, ⟨125, 327, 190⟩, ⟨3, 327, 189⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
