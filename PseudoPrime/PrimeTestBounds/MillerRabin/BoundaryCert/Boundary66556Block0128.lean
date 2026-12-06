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
/-- Exact signed convolution for coefficient 66556 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -210434433393343235652258962 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 64, 453⟩, ⟨3, 64, 452⟩, ⟨125, 65, 452⟩, ⟨3, 65, 451⟩,
      ⟨125, 66, 451⟩, ⟨3, 66, 450⟩, ⟨125, 67, 450⟩, ⟨3, 67, 449⟩,
      ⟨125, 68, 449⟩, ⟨3, 68, 448⟩, ⟨125, 69, 448⟩, ⟨3, 69, 447⟩,
      ⟨125, 70, 447⟩, ⟨3, 70, 446⟩, ⟨125, 71, 446⟩, ⟨3, 71, 445⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66556 - (9344 + i) + 1)) = 14396958985077737575217929959 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 72, 445⟩, ⟨3, 72, 444⟩, ⟨125, 73, 444⟩, ⟨3, 73, 443⟩,
      ⟨125, 74, 443⟩, ⟨3, 74, 442⟩, ⟨125, 75, 442⟩, ⟨3, 75, 441⟩,
      ⟨125, 76, 441⟩, ⟨3, 76, 440⟩, ⟨125, 77, 440⟩, ⟨3, 77, 439⟩,
      ⟨125, 78, 439⟩, ⟨3, 78, 438⟩, ⟨125, 79, 438⟩, ⟨3, 79, 437⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 9112617567021114762989970298 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 80, 437⟩, ⟨3, 80, 436⟩, ⟨125, 81, 436⟩, ⟨3, 81, 435⟩,
      ⟨125, 82, 435⟩, ⟨3, 82, 434⟩, ⟨125, 83, 434⟩, ⟨3, 83, 433⟩,
      ⟨125, 84, 433⟩, ⟨3, 84, 432⟩, ⟨125, 85, 432⟩, ⟨3, 85, 431⟩,
      ⟨125, 86, 431⟩, ⟨3, 86, 430⟩, ⟨125, 87, 430⟩, ⟨3, 87, 429⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66556 - (11392 + i) + 1)) = 53657949672987128269314671739 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 88, 429⟩, ⟨3, 88, 428⟩, ⟨125, 89, 428⟩, ⟨3, 89, 427⟩,
      ⟨125, 90, 427⟩, ⟨3, 90, 426⟩, ⟨125, 91, 426⟩, ⟨3, 91, 425⟩,
      ⟨125, 92, 425⟩, ⟨3, 92, 424⟩, ⟨125, 93, 424⟩, ⟨3, 93, 423⟩,
      ⟨125, 94, 423⟩, ⟨3, 94, 422⟩, ⟨125, 95, 422⟩, ⟨3, 95, 421⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
