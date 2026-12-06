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
/-- Exact signed convolution for coefficient 66558 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 688872648648253361038432123766831 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 232, 285⟩, ⟨1, 232, 284⟩, ⟨127, 233, 284⟩, ⟨1, 233, 283⟩,
      ⟨127, 234, 283⟩, ⟨1, 234, 282⟩, ⟨127, 235, 282⟩, ⟨1, 235, 281⟩,
      ⟨127, 236, 281⟩, ⟨1, 236, 280⟩, ⟨127, 237, 280⟩, ⟨1, 237, 279⟩,
      ⟨127, 238, 279⟩, ⟨1, 238, 278⟩, ⟨127, 239, 278⟩, ⟨1, 239, 277⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
