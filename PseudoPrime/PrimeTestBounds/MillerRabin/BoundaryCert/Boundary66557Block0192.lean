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
/-- Exact signed convolution for coefficient 66557 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 87126969477137853831924045496 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 96, 421⟩, ⟨2, 96, 420⟩, ⟨126, 97, 420⟩, ⟨2, 97, 419⟩,
      ⟨126, 98, 419⟩, ⟨2, 98, 418⟩, ⟨126, 99, 418⟩, ⟨2, 99, 417⟩,
      ⟨126, 100, 417⟩, ⟨2, 100, 416⟩, ⟨126, 101, 416⟩, ⟨2, 101, 415⟩,
      ⟨126, 102, 415⟩, ⟨2, 102, 414⟩, ⟨126, 103, 414⟩, ⟨2, 103, 413⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -61319108692715320054083849710 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 104, 413⟩, ⟨2, 104, 412⟩, ⟨126, 105, 412⟩, ⟨2, 105, 411⟩,
      ⟨126, 106, 411⟩, ⟨2, 106, 410⟩, ⟨126, 107, 410⟩, ⟨2, 107, 409⟩,
      ⟨126, 108, 409⟩, ⟨2, 108, 408⟩, ⟨126, 109, 408⟩, ⟨2, 109, 407⟩,
      ⟨126, 110, 407⟩, ⟨2, 110, 406⟩, ⟨126, 111, 406⟩, ⟨2, 111, 405⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 367984010769845952210888723499 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 112, 405⟩, ⟨2, 112, 404⟩, ⟨126, 113, 404⟩, ⟨2, 113, 403⟩,
      ⟨126, 114, 403⟩, ⟨2, 114, 402⟩, ⟨126, 115, 402⟩, ⟨2, 115, 401⟩,
      ⟨126, 116, 401⟩, ⟨2, 116, 400⟩, ⟨126, 117, 400⟩, ⟨2, 117, 399⟩,
      ⟨126, 118, 399⟩, ⟨2, 118, 398⟩, ⟨126, 119, 398⟩, ⟨2, 119, 397⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1561642205491209931001782997889 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 120, 397⟩, ⟨2, 120, 396⟩, ⟨126, 121, 396⟩, ⟨2, 121, 395⟩,
      ⟨126, 122, 395⟩, ⟨2, 122, 394⟩, ⟨126, 123, 394⟩, ⟨2, 123, 393⟩,
      ⟨126, 124, 393⟩, ⟨2, 124, 392⟩, ⟨126, 125, 392⟩, ⟨2, 125, 391⟩,
      ⟨126, 126, 391⟩, ⟨2, 126, 390⟩, ⟨126, 127, 390⟩, ⟨2, 127, 389⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
