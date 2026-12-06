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
/-- Exact signed convolution for coefficient 66558 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 13008591025822998687888215983833 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 160, 357⟩, ⟨1, 160, 356⟩, ⟨127, 161, 356⟩, ⟨1, 161, 355⟩,
      ⟨127, 162, 355⟩, ⟨1, 162, 354⟩, ⟨127, 163, 354⟩, ⟨1, 163, 353⟩,
      ⟨127, 164, 353⟩, ⟨1, 164, 352⟩, ⟨127, 165, 352⟩, ⟨1, 165, 351⟩,
      ⟨127, 166, 351⟩, ⟨1, 166, 350⟩, ⟨127, 167, 350⟩, ⟨1, 167, 349⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
