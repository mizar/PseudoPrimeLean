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
/-- Exact signed convolution for coefficient 66558 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 408810644987123509786218031 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 32, 485⟩, ⟨1, 32, 484⟩, ⟨127, 33, 484⟩, ⟨1, 33, 483⟩,
      ⟨127, 34, 483⟩, ⟨1, 34, 482⟩, ⟨127, 35, 482⟩, ⟨1, 35, 481⟩,
      ⟨127, 36, 481⟩, ⟨1, 36, 480⟩, ⟨127, 37, 480⟩, ⟨1, 37, 479⟩,
      ⟨127, 38, 479⟩, ⟨1, 38, 478⟩, ⟨127, 39, 478⟩, ⟨1, 39, 477⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 405894070533805742896113466 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 40, 477⟩, ⟨1, 40, 476⟩, ⟨127, 41, 476⟩, ⟨1, 41, 475⟩,
      ⟨127, 42, 475⟩, ⟨1, 42, 474⟩, ⟨127, 43, 474⟩, ⟨1, 43, 473⟩,
      ⟨127, 44, 473⟩, ⟨1, 44, 472⟩, ⟨127, 45, 472⟩, ⟨1, 45, 471⟩,
      ⟨127, 46, 471⟩, ⟨1, 46, 470⟩, ⟨127, 47, 470⟩, ⟨1, 47, 469⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -216772002162004388967852446 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 48, 469⟩, ⟨1, 48, 468⟩, ⟨127, 49, 468⟩, ⟨1, 49, 467⟩,
      ⟨127, 50, 467⟩, ⟨1, 50, 466⟩, ⟨127, 51, 466⟩, ⟨1, 51, 465⟩,
      ⟨127, 52, 465⟩, ⟨1, 52, 464⟩, ⟨127, 53, 464⟩, ⟨1, 53, 463⟩,
      ⟨127, 54, 463⟩, ⟨1, 54, 462⟩, ⟨127, 55, 462⟩, ⟨1, 55, 461⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3816849245889953708220714149 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 56, 461⟩, ⟨1, 56, 460⟩, ⟨127, 57, 460⟩, ⟨1, 57, 459⟩,
      ⟨127, 58, 459⟩, ⟨1, 58, 458⟩, ⟨127, 59, 458⟩, ⟨1, 59, 457⟩,
      ⟨127, 60, 457⟩, ⟨1, 60, 456⟩, ⟨127, 61, 456⟩, ⟨1, 61, 455⟩,
      ⟨127, 62, 455⟩, ⟨1, 62, 454⟩, ⟨127, 63, 454⟩, ⟨1, 63, 453⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
