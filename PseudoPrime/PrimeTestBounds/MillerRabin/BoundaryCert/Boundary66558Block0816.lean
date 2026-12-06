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
/-- Exact signed convolution for coefficient 66558 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -31100031670399200321175447587 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 408, 109⟩, ⟨1, 408, 108⟩, ⟨127, 409, 108⟩, ⟨1, 409, 107⟩,
      ⟨127, 410, 107⟩, ⟨1, 410, 106⟩, ⟨127, 411, 106⟩, ⟨1, 411, 105⟩,
      ⟨127, 412, 105⟩, ⟨1, 412, 104⟩, ⟨127, 413, 104⟩, ⟨1, 413, 103⟩,
      ⟨127, 414, 103⟩, ⟨1, 414, 102⟩, ⟨127, 415, 102⟩, ⟨1, 415, 101⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
