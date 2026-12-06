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
/-- Exact signed convolution for coefficient 66559 on indices 8320 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_64 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 14184446875894690893393880679 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 64, 453⟩, ⟨128, 65, 452⟩, ⟨128, 66, 451⟩, ⟨128, 67, 450⟩,
      ⟨128, 68, 449⟩, ⟨128, 69, 448⟩, ⟨128, 70, 447⟩, ⟨128, 71, 446⟩,
      ⟨128, 72, 445⟩, ⟨128, 73, 444⟩, ⟨128, 74, 443⟩, ⟨128, 75, 442⟩,
      ⟨128, 76, 441⟩, ⟨128, 77, 440⟩, ⟨128, 78, 439⟩, ⟨128, 79, 438⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 10368 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_80 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66559 - (10368 + i) + 1)) = 62761376653150109501202117795 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 80, 437⟩, ⟨128, 81, 436⟩, ⟨128, 82, 435⟩, ⟨128, 83, 434⟩,
      ⟨128, 84, 433⟩, ⟨128, 85, 432⟩, ⟨128, 86, 431⟩, ⟨128, 87, 430⟩,
      ⟨128, 88, 429⟩, ⟨128, 89, 428⟩, ⟨128, 90, 427⟩, ⟨128, 91, 426⟩,
      ⟨128, 92, 425⟩, ⟨128, 93, 424⟩, ⟨128, 94, 423⟩, ⟨128, 95, 422⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 12416 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_96 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 25805348096944905444291770621 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 96, 421⟩, ⟨128, 97, 420⟩, ⟨128, 98, 419⟩, ⟨128, 99, 418⟩,
      ⟨128, 100, 417⟩, ⟨128, 101, 416⟩, ⟨128, 102, 415⟩, ⟨128, 103, 414⟩,
      ⟨128, 104, 413⟩, ⟨128, 105, 412⟩, ⟨128, 106, 411⟩, ⟨128, 107, 410⟩,
      ⟨128, 108, 409⟩, ⟨128, 109, 408⟩, ⟨128, 110, 407⟩, ⟨128, 111, 406⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 14464 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_112 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1929439006755351636103609353896 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 112, 405⟩, ⟨128, 113, 404⟩, ⟨128, 114, 403⟩, ⟨128, 115, 402⟩,
      ⟨128, 116, 401⟩, ⟨128, 117, 400⟩, ⟨128, 118, 399⟩, ⟨128, 119, 398⟩,
      ⟨128, 120, 397⟩, ⟨128, 121, 396⟩, ⟨128, 122, 395⟩, ⟨128, 123, 394⟩,
      ⟨128, 124, 393⟩, ⟨128, 125, 392⟩, ⟨128, 126, 391⟩, ⟨128, 127, 390⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
