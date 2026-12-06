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
/-- Exact signed convolution for coefficient 66558 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 11646302797625987913599911497 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 432, 85⟩, ⟨1, 432, 84⟩, ⟨127, 433, 84⟩, ⟨1, 433, 83⟩,
      ⟨127, 434, 83⟩, ⟨1, 434, 82⟩, ⟨127, 435, 82⟩, ⟨1, 435, 81⟩,
      ⟨127, 436, 81⟩, ⟨1, 436, 80⟩, ⟨127, 437, 80⟩, ⟨1, 437, 79⟩,
      ⟨127, 438, 79⟩, ⟨1, 438, 78⟩, ⟨127, 439, 78⟩, ⟨1, 439, 77⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
