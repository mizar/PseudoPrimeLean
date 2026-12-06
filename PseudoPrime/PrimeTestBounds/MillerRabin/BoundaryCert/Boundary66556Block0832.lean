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
/-- Exact signed convolution for coefficient 66556 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 98346680087882350502945808674 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 416, 101⟩, ⟨3, 416, 100⟩, ⟨125, 417, 100⟩, ⟨3, 417, 99⟩,
      ⟨125, 418, 99⟩, ⟨3, 418, 98⟩, ⟨125, 419, 98⟩, ⟨3, 419, 97⟩,
      ⟨125, 420, 97⟩, ⟨3, 420, 96⟩, ⟨125, 421, 96⟩, ⟨3, 421, 95⟩,
      ⟨125, 422, 95⟩, ⟨3, 422, 94⟩, ⟨125, 423, 94⟩, ⟨3, 423, 93⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32852346793177190444161511347 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 424, 93⟩, ⟨3, 424, 92⟩, ⟨125, 425, 92⟩, ⟨3, 425, 91⟩,
      ⟨125, 426, 91⟩, ⟨3, 426, 90⟩, ⟨125, 427, 90⟩, ⟨3, 427, 89⟩,
      ⟨125, 428, 89⟩, ⟨3, 428, 88⟩, ⟨125, 429, 88⟩, ⟨3, 429, 87⟩,
      ⟨125, 430, 87⟩, ⟨3, 430, 86⟩, ⟨125, 431, 86⟩, ⟨3, 431, 85⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 11673870088207425259544228744 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 432, 85⟩, ⟨3, 432, 84⟩, ⟨125, 433, 84⟩, ⟨3, 433, 83⟩,
      ⟨125, 434, 83⟩, ⟨3, 434, 82⟩, ⟨125, 435, 82⟩, ⟨3, 435, 81⟩,
      ⟨125, 436, 81⟩, ⟨3, 436, 80⟩, ⟨125, 437, 80⟩, ⟨3, 437, 79⟩,
      ⟨125, 438, 79⟩, ⟨3, 438, 78⟩, ⟨125, 439, 78⟩, ⟨3, 439, 77⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66556 - (56448 + i) + 1)) = 10094898132775429408140434337 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 440, 77⟩, ⟨3, 440, 76⟩, ⟨125, 441, 76⟩, ⟨3, 441, 75⟩,
      ⟨125, 442, 75⟩, ⟨3, 442, 74⟩, ⟨125, 443, 74⟩, ⟨3, 443, 73⟩,
      ⟨125, 444, 73⟩, ⟨3, 444, 72⟩, ⟨125, 445, 72⟩, ⟨3, 445, 71⟩,
      ⟨125, 446, 71⟩, ⟨3, 446, 70⟩, ⟨125, 447, 70⟩, ⟨3, 447, 69⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
