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
/-- Exact signed convolution for coefficient 66557 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66557 - (8320 + i) + 1)) = -210424157905921139420311701 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 64, 453⟩, ⟨2, 64, 452⟩, ⟨126, 65, 452⟩, ⟨2, 65, 451⟩,
      ⟨126, 66, 451⟩, ⟨2, 66, 450⟩, ⟨126, 67, 450⟩, ⟨2, 67, 449⟩,
      ⟨126, 68, 449⟩, ⟨2, 68, 448⟩, ⟨126, 69, 448⟩, ⟨2, 69, 447⟩,
      ⟨126, 70, 447⟩, ⟨2, 70, 446⟩, ⟨126, 71, 446⟩, ⟨2, 71, 445⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 14396256117223578683807720187 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 72, 445⟩, ⟨2, 72, 444⟩, ⟨126, 73, 444⟩, ⟨2, 73, 443⟩,
      ⟨126, 74, 443⟩, ⟨2, 74, 442⟩, ⟨126, 75, 442⟩, ⟨2, 75, 441⟩,
      ⟨126, 76, 441⟩, ⟨2, 76, 440⟩, ⟨126, 77, 440⟩, ⟨2, 77, 439⟩,
      ⟨126, 78, 439⟩, ⟨2, 78, 438⟩, ⟨126, 79, 438⟩, ⟨2, 79, 437⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 9112172660476224420866567891 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 80, 437⟩, ⟨2, 80, 436⟩, ⟨126, 81, 436⟩, ⟨2, 81, 435⟩,
      ⟨126, 82, 435⟩, ⟨2, 82, 434⟩, ⟨126, 83, 434⟩, ⟨2, 83, 433⟩,
      ⟨126, 84, 433⟩, ⟨2, 84, 432⟩, ⟨126, 85, 432⟩, ⟨2, 85, 431⟩,
      ⟨126, 86, 431⟩, ⟨2, 86, 430⟩, ⟨126, 87, 430⟩, ⟨2, 87, 429⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66557 - (11392 + i) + 1)) = 53655330902500442172984420234 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 88, 429⟩, ⟨2, 88, 428⟩, ⟨126, 89, 428⟩, ⟨2, 89, 427⟩,
      ⟨126, 90, 427⟩, ⟨2, 90, 426⟩, ⟨126, 91, 426⟩, ⟨2, 91, 425⟩,
      ⟨126, 92, 425⟩, ⟨2, 92, 424⟩, ⟨126, 93, 424⟩, ⟨2, 93, 423⟩,
      ⟨126, 94, 423⟩, ⟨2, 94, 422⟩, ⟨126, 95, 422⟩, ⟨2, 95, 421⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
