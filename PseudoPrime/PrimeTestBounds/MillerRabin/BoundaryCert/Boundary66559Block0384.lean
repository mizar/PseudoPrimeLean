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
/-- Exact signed convolution for coefficient 66559 on indices 49280 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_384 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2720458920858927186386232053929 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 384, 133⟩, ⟨128, 385, 132⟩, ⟨128, 386, 131⟩, ⟨128, 387, 130⟩,
      ⟨128, 388, 129⟩, ⟨128, 389, 128⟩, ⟨128, 390, 127⟩, ⟨128, 391, 126⟩,
      ⟨128, 392, 125⟩, ⟨128, 393, 124⟩, ⟨128, 394, 123⟩, ⟨128, 395, 122⟩,
      ⟨128, 396, 121⟩, ⟨128, 397, 120⟩, ⟨128, 398, 119⟩, ⟨128, 399, 118⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 51328 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_400 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 119942566520925036650155525953 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 400, 117⟩, ⟨128, 401, 116⟩, ⟨128, 402, 115⟩, ⟨128, 403, 114⟩,
      ⟨128, 404, 113⟩, ⟨128, 405, 112⟩, ⟨128, 406, 111⟩, ⟨128, 407, 110⟩,
      ⟨128, 408, 109⟩, ⟨128, 409, 108⟩, ⟨128, 410, 107⟩, ⟨128, 411, 106⟩,
      ⟨128, 412, 105⟩, ⟨128, 413, 104⟩, ⟨128, 414, 103⟩, ⟨128, 415, 102⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 53376 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_416 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 131369534230535512482429814814 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 416, 101⟩, ⟨128, 417, 100⟩, ⟨128, 418, 99⟩, ⟨128, 419, 98⟩,
      ⟨128, 420, 97⟩, ⟨128, 421, 96⟩, ⟨128, 422, 95⟩, ⟨128, 423, 94⟩,
      ⟨128, 424, 93⟩, ⟨128, 425, 92⟩, ⟨128, 426, 91⟩, ⟨128, 427, 90⟩,
      ⟨128, 428, 89⟩, ⟨128, 429, 88⟩, ⟨128, 430, 87⟩, ⟨128, 431, 86⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 55424 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_432 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66559 - (55424 + i) + 1)) = 21784118447511198240781467720 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 432, 85⟩, ⟨128, 433, 84⟩, ⟨128, 434, 83⟩, ⟨128, 435, 82⟩,
      ⟨128, 436, 81⟩, ⟨128, 437, 80⟩, ⟨128, 438, 79⟩, ⟨128, 439, 78⟩,
      ⟨128, 440, 77⟩, ⟨128, 441, 76⟩, ⟨128, 442, 75⟩, ⟨128, 443, 74⟩,
      ⟨128, 444, 73⟩, ⟨128, 445, 72⟩, ⟨128, 446, 71⟩, ⟨128, 447, 70⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
