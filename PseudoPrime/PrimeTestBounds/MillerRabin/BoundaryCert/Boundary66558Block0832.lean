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
/-- Exact signed convolution for coefficient 66558 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 98321289125714325575644698190 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 416, 101⟩, ⟨1, 416, 100⟩, ⟨127, 417, 100⟩, ⟨1, 417, 99⟩,
      ⟨127, 418, 99⟩, ⟨1, 418, 98⟩, ⟨127, 419, 98⟩, ⟨1, 419, 97⟩,
      ⟨127, 420, 97⟩, ⟨1, 420, 96⟩, ⟨127, 421, 96⟩, ⟨1, 421, 95⟩,
      ⟨127, 422, 95⟩, ⟨1, 422, 94⟩, ⟨127, 423, 94⟩, ⟨1, 423, 93⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32991586093081793252453058267 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 424, 93⟩, ⟨1, 424, 92⟩, ⟨127, 425, 92⟩, ⟨1, 425, 91⟩,
      ⟨127, 426, 91⟩, ⟨1, 426, 90⟩, ⟨127, 427, 90⟩, ⟨1, 427, 89⟩,
      ⟨127, 428, 89⟩, ⟨1, 428, 88⟩, ⟨127, 429, 88⟩, ⟨1, 429, 87⟩,
      ⟨127, 430, 87⟩, ⟨1, 430, 86⟩, ⟨127, 431, 86⟩, ⟨1, 431, 85⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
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
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 56448 through 57471.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_880 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (56448 + i + 1) *
      refinedSplineSample (66558 - (56448 + i) + 1)) = 10132703908644409093615351027 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 440, 77⟩, ⟨1, 440, 76⟩, ⟨127, 441, 76⟩, ⟨1, 441, 75⟩,
      ⟨127, 442, 75⟩, ⟨1, 442, 74⟩, ⟨127, 443, 74⟩, ⟨1, 443, 73⟩,
      ⟨127, 444, 73⟩, ⟨1, 444, 72⟩, ⟨127, 445, 72⟩, ⟨1, 445, 71⟩,
      ⟨127, 446, 71⟩, ⟨1, 446, 70⟩, ⟨127, 447, 70⟩, ⟨1, 447, 69⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
