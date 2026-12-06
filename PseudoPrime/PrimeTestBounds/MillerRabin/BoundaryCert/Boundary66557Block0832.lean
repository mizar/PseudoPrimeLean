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
/-- Exact signed convolution for coefficient 66557 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 98334114289301408826167594979 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 416, 101⟩, ⟨2, 416, 100⟩, ⟨126, 417, 100⟩, ⟨2, 417, 99⟩,
      ⟨126, 418, 99⟩, ⟨2, 418, 98⟩, ⟨126, 419, 98⟩, ⟨2, 419, 97⟩,
      ⟨126, 420, 97⟩, ⟨2, 420, 96⟩, ⟨126, 421, 96⟩, ⟨2, 421, 95⟩,
      ⟨126, 422, 95⟩, ⟨2, 422, 94⟩, ⟨126, 423, 94⟩, ⟨2, 423, 93⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66557 - (54400 + i) + 1)) = 32921925016593528621499669922 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 424, 93⟩, ⟨2, 424, 92⟩, ⟨126, 425, 92⟩, ⟨2, 425, 91⟩,
      ⟨126, 426, 91⟩, ⟨2, 426, 90⟩, ⟨126, 427, 90⟩, ⟨2, 427, 89⟩,
      ⟨126, 428, 89⟩, ⟨2, 428, 88⟩, ⟨126, 429, 88⟩, ⟨2, 429, 87⟩,
      ⟨126, 430, 87⟩, ⟨2, 430, 86⟩, ⟨126, 431, 86⟩, ⟨2, 431, 85⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 11660081677958020309184991160 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 432, 85⟩, ⟨2, 432, 84⟩, ⟨126, 433, 84⟩, ⟨2, 433, 83⟩,
      ⟨126, 434, 83⟩, ⟨2, 434, 82⟩, ⟨126, 435, 82⟩, ⟨2, 435, 81⟩,
      ⟨126, 436, 81⟩, ⟨2, 436, 80⟩, ⟨126, 437, 80⟩, ⟨2, 437, 79⟩,
      ⟨126, 438, 79⟩, ⟨2, 438, 78⟩, ⟨126, 439, 78⟩, ⟨2, 439, 77⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66557 - (56448 + i) + 1)) = 10113808312305226377635633926 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 440, 77⟩, ⟨2, 440, 76⟩, ⟨126, 441, 76⟩, ⟨2, 441, 75⟩,
      ⟨126, 442, 75⟩, ⟨2, 442, 74⟩, ⟨126, 443, 74⟩, ⟨2, 443, 73⟩,
      ⟨126, 444, 73⟩, ⟨2, 444, 72⟩, ⟨126, 445, 72⟩, ⟨2, 445, 71⟩,
      ⟨126, 446, 71⟩, ⟨2, 446, 70⟩, ⟨126, 447, 70⟩, ⟨2, 447, 69⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
