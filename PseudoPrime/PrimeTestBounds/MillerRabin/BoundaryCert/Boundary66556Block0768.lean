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

/-! # Finite convolution blocks at the spline boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1428651875636225241932397500053 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 384, 133⟩, ⟨3, 384, 132⟩, ⟨125, 385, 132⟩, ⟨3, 385, 131⟩,
      ⟨125, 386, 131⟩, ⟨3, 386, 130⟩, ⟨125, 387, 130⟩, ⟨3, 387, 129⟩,
      ⟨125, 388, 129⟩, ⟨3, 388, 128⟩, ⟨125, 389, 128⟩, ⟨3, 389, 127⟩,
      ⟨125, 390, 127⟩, ⟨3, 390, 126⟩, ⟨125, 391, 126⟩, ⟨3, 391, 125⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1293125268866531957203182745903 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 392, 125⟩, ⟨3, 392, 124⟩, ⟨125, 393, 124⟩, ⟨3, 393, 123⟩,
      ⟨125, 394, 123⟩, ⟨3, 394, 122⟩, ⟨125, 395, 122⟩, ⟨3, 395, 121⟩,
      ⟨125, 396, 121⟩, ⟨3, 396, 120⟩, ⟨125, 397, 120⟩, ⟨3, 397, 119⟩,
      ⟨125, 398, 119⟩, ⟨3, 398, 118⟩, ⟨125, 399, 118⟩, ⟨3, 399, 117⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 149138177235566051271271832906 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 400, 117⟩, ⟨3, 400, 116⟩, ⟨125, 401, 116⟩, ⟨3, 401, 115⟩,
      ⟨125, 402, 115⟩, ⟨3, 402, 114⟩, ⟨125, 403, 114⟩, ⟨3, 403, 113⟩,
      ⟨125, 404, 113⟩, ⟨3, 404, 112⟩, ⟨125, 405, 112⟩, ⟨3, 405, 111⟩,
      ⟨125, 406, 111⟩, ⟨3, 406, 110⟩, ⟨125, 407, 110⟩, ⟨3, 407, 109⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66556 - (52352 + i) + 1)) = -30779181449675167317077224072 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 408, 109⟩, ⟨3, 408, 108⟩, ⟨125, 409, 108⟩, ⟨3, 409, 107⟩,
      ⟨125, 410, 107⟩, ⟨3, 410, 106⟩, ⟨125, 411, 106⟩, ⟨3, 411, 105⟩,
      ⟨125, 412, 105⟩, ⟨3, 412, 104⟩, ⟨125, 413, 104⟩, ⟨3, 413, 103⟩,
      ⟨125, 414, 103⟩, ⟨3, 414, 102⟩, ⟨125, 415, 102⟩, ⟨3, 415, 101⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
