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
/-- Exact signed convolution for coefficient 66556 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = 483047057166794917401960503 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 448, 69⟩, ⟨3, 448, 68⟩, ⟨125, 449, 68⟩, ⟨3, 449, 67⟩,
      ⟨125, 450, 67⟩, ⟨3, 450, 66⟩, ⟨125, 451, 66⟩, ⟨3, 451, 65⟩,
      ⟨125, 452, 65⟩, ⟨3, 452, 64⟩, ⟨125, 453, 64⟩, ⟨3, 453, 63⟩,
      ⟨125, 454, 63⟩, ⟨3, 454, 62⟩, ⟨125, 455, 62⟩, ⟨3, 455, 61⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3130747478479351214412033372 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 456, 61⟩, ⟨3, 456, 60⟩, ⟨125, 457, 60⟩, ⟨3, 457, 59⟩,
      ⟨125, 458, 59⟩, ⟨3, 458, 58⟩, ⟨125, 459, 58⟩, ⟨3, 459, 57⟩,
      ⟨125, 460, 57⟩, ⟨3, 460, 56⟩, ⟨125, 461, 56⟩, ⟨3, 461, 55⟩,
      ⟨125, 462, 55⟩, ⟨3, 462, 54⟩, ⟨125, 463, 54⟩, ⟨3, 463, 53⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66556 - (59520 + i) + 1)) = -732624161230646137410074928 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 464, 53⟩, ⟨3, 464, 52⟩, ⟨125, 465, 52⟩, ⟨3, 465, 51⟩,
      ⟨125, 466, 51⟩, ⟨3, 466, 50⟩, ⟨125, 467, 50⟩, ⟨3, 467, 49⟩,
      ⟨125, 468, 49⟩, ⟨3, 468, 48⟩, ⟨125, 469, 48⟩, ⟨3, 469, 47⟩,
      ⟨125, 470, 47⟩, ⟨3, 470, 46⟩, ⟨125, 471, 46⟩, ⟨3, 471, 45⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 972967464748895790292784328 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 472, 45⟩, ⟨3, 472, 44⟩, ⟨125, 473, 44⟩, ⟨3, 473, 43⟩,
      ⟨125, 474, 43⟩, ⟨3, 474, 42⟩, ⟨125, 475, 42⟩, ⟨3, 475, 41⟩,
      ⟨125, 476, 41⟩, ⟨3, 476, 40⟩, ⟨125, 477, 40⟩, ⟨3, 477, 39⟩,
      ⟨125, 478, 39⟩, ⟨3, 478, 38⟩, ⟨125, 479, 38⟩, ⟨3, 479, 37⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
