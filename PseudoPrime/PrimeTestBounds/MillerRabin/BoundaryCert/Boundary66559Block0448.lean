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
/-- Exact signed convolution for coefficient 66559 on indices 57472 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_448 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3609219505684040558667256990 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 448, 69⟩, ⟨128, 449, 68⟩, ⟨128, 450, 67⟩, ⟨128, 451, 66⟩,
      ⟨128, 452, 65⟩, ⟨128, 453, 64⟩, ⟨128, 454, 63⟩, ⟨128, 455, 62⟩,
      ⟨128, 456, 61⟩, ⟨128, 457, 60⟩, ⟨128, 458, 59⟩, ⟨128, 459, 58⟩,
      ⟨128, 460, 57⟩, ⟨128, 461, 56⟩, ⟨128, 462, 55⟩, ⟨128, 463, 54⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 59520 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_464 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = 238387861331587984390001793 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 464, 53⟩, ⟨128, 465, 52⟩, ⟨128, 466, 51⟩, ⟨128, 467, 50⟩,
      ⟨128, 468, 49⟩, ⟨128, 469, 48⟩, ⟨128, 470, 47⟩, ⟨128, 471, 46⟩,
      ⟨128, 472, 45⟩, ⟨128, 473, 44⟩, ⟨128, 474, 43⟩, ⟨128, 475, 42⟩,
      ⟨128, 476, 41⟩, ⟨128, 477, 40⟩, ⟨128, 478, 39⟩, ⟨128, 479, 38⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 61568 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_480 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -329435026298527268632717600 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 480, 37⟩, ⟨128, 481, 36⟩, ⟨128, 482, 35⟩, ⟨128, 483, 34⟩,
      ⟨128, 484, 33⟩, ⟨128, 485, 32⟩, ⟨128, 486, 31⟩, ⟨128, 487, 30⟩,
      ⟨128, 488, 29⟩, ⟨128, 489, 28⟩, ⟨128, 490, 27⟩, ⟨128, 491, 26⟩,
      ⟨128, 492, 25⟩, ⟨128, 493, 24⟩, ⟨128, 494, 23⟩, ⟨128, 495, 22⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 63616 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_496 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -87255899400845571348290266 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 496, 21⟩, ⟨128, 497, 20⟩, ⟨128, 498, 19⟩, ⟨128, 499, 18⟩,
      ⟨128, 500, 17⟩, ⟨128, 501, 16⟩, ⟨128, 502, 15⟩, ⟨128, 503, 14⟩,
      ⟨128, 504, 13⟩, ⟨128, 505, 12⟩, ⟨128, 506, 11⟩, ⟨128, 507, 10⟩,
      ⟨128, 508, 9⟩, ⟨128, 509, 8⟩, ⟨128, 510, 7⟩, ⟨128, 511, 6⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
