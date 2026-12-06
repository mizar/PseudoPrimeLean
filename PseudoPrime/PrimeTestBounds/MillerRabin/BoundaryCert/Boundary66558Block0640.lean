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
/-- Exact signed convolution for coefficient 66558 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 287176778735165942829012820511643 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 320, 197⟩, ⟨1, 320, 196⟩, ⟨127, 321, 196⟩, ⟨1, 321, 195⟩,
      ⟨127, 322, 195⟩, ⟨1, 322, 194⟩, ⟨127, 323, 194⟩, ⟨1, 323, 193⟩,
      ⟨127, 324, 193⟩, ⟨1, 324, 192⟩, ⟨127, 325, 192⟩, ⟨1, 325, 191⟩,
      ⟨127, 326, 191⟩, ⟨1, 326, 190⟩, ⟨127, 327, 190⟩, ⟨1, 327, 189⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
