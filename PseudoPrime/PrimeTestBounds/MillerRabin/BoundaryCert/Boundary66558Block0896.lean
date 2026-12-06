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
/-- Exact signed convolution for coefficient 66558 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = 472495168893387875519788759 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 448, 69⟩, ⟨1, 448, 68⟩, ⟨127, 449, 68⟩, ⟨1, 449, 67⟩,
      ⟨127, 450, 67⟩, ⟨1, 450, 66⟩, ⟨127, 451, 66⟩, ⟨1, 451, 65⟩,
      ⟨127, 452, 65⟩, ⟨1, 452, 64⟩, ⟨127, 453, 64⟩, ⟨1, 453, 63⟩,
      ⟨127, 454, 63⟩, ⟨1, 454, 62⟩, ⟨127, 455, 62⟩, ⟨1, 455, 61⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3138240683335295346996228388 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 456, 61⟩, ⟨1, 456, 60⟩, ⟨127, 457, 60⟩, ⟨1, 457, 59⟩,
      ⟨127, 458, 59⟩, ⟨1, 458, 58⟩, ⟨127, 459, 58⟩, ⟨1, 459, 57⟩,
      ⟨127, 460, 57⟩, ⟨1, 460, 56⟩, ⟨127, 461, 56⟩, ⟨1, 461, 55⟩,
      ⟨127, 462, 55⟩, ⟨1, 462, 54⟩, ⟨127, 463, 54⟩, ⟨1, 463, 53⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -730616314077784383461629677 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 464, 53⟩, ⟨1, 464, 52⟩, ⟨127, 465, 52⟩, ⟨1, 465, 51⟩,
      ⟨127, 466, 51⟩, ⟨1, 466, 50⟩, ⟨127, 467, 50⟩, ⟨1, 467, 49⟩,
      ⟨127, 468, 49⟩, ⟨1, 468, 48⟩, ⟨127, 469, 48⟩, ⟨1, 469, 47⟩,
      ⟨127, 470, 47⟩, ⟨1, 470, 46⟩, ⟨127, 471, 46⟩, ⟨1, 471, 45⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 969653339662362266407226306 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 472, 45⟩, ⟨1, 472, 44⟩, ⟨127, 473, 44⟩, ⟨1, 473, 43⟩,
      ⟨127, 474, 43⟩, ⟨1, 474, 42⟩, ⟨127, 475, 42⟩, ⟨1, 475, 41⟩,
      ⟨127, 476, 41⟩, ⟨1, 476, 40⟩, ⟨127, 477, 40⟩, ⟨1, 477, 39⟩,
      ⟨127, 478, 39⟩, ⟨1, 478, 38⟩, ⟨127, 479, 38⟩, ⟨1, 479, 37⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
