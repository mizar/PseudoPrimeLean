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
/-- Exact signed convolution for coefficient 66557 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 287087130197150622866593902708613 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 320, 197⟩, ⟨2, 320, 196⟩, ⟨126, 321, 196⟩, ⟨2, 321, 195⟩,
      ⟨126, 322, 195⟩, ⟨2, 322, 194⟩, ⟨126, 323, 194⟩, ⟨2, 323, 193⟩,
      ⟨126, 324, 193⟩, ⟨2, 324, 192⟩, ⟨126, 325, 192⟩, ⟨2, 325, 191⟩,
      ⟨126, 326, 191⟩, ⟨2, 326, 190⟩, ⟨126, 327, 190⟩, ⟨2, 327, 189⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
