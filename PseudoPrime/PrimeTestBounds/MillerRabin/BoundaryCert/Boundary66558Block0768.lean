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
/-- Exact signed convolution for coefficient 66558 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1425532730532271403868664394422 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 384, 133⟩, ⟨1, 384, 132⟩, ⟨127, 385, 132⟩, ⟨1, 385, 131⟩,
      ⟨127, 386, 131⟩, ⟨1, 386, 130⟩, ⟨127, 387, 130⟩, ⟨1, 387, 129⟩,
      ⟨127, 388, 129⟩, ⟨1, 388, 128⟩, ⟨127, 389, 128⟩, ⟨1, 389, 127⟩,
      ⟨127, 390, 127⟩, ⟨1, 390, 126⟩, ⟨127, 391, 126⟩, ⟨1, 391, 125⟩])
  decide_cbv

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
