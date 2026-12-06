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
/-- Exact signed convolution for coefficient 66558 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 87122717854917251808232377275 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 96, 421⟩, ⟨1, 96, 420⟩, ⟨127, 97, 420⟩, ⟨1, 97, 419⟩,
      ⟨127, 98, 419⟩, ⟨1, 98, 418⟩, ⟨127, 99, 418⟩, ⟨1, 99, 417⟩,
      ⟨127, 100, 417⟩, ⟨1, 100, 416⟩, ⟨127, 101, 416⟩, ⟨1, 101, 415⟩,
      ⟨127, 102, 415⟩, ⟨1, 102, 414⟩, ⟨127, 103, 414⟩, ⟨1, 103, 413⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -61316113445496954841464452332 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 104, 413⟩, ⟨1, 104, 412⟩, ⟨127, 105, 412⟩, ⟨1, 105, 411⟩,
      ⟨127, 106, 411⟩, ⟨1, 106, 410⟩, ⟨127, 107, 410⟩, ⟨1, 107, 409⟩,
      ⟨127, 108, 409⟩, ⟨1, 108, 408⟩, ⟨127, 109, 408⟩, ⟨1, 109, 407⟩,
      ⟨127, 110, 407⟩, ⟨1, 110, 406⟩, ⟨127, 111, 406⟩, ⟨1, 111, 405⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66558 - (14464 + i) + 1)) = 367966097492598680897421290003 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 112, 405⟩, ⟨1, 112, 404⟩, ⟨127, 113, 404⟩, ⟨1, 113, 403⟩,
      ⟨127, 114, 403⟩, ⟨1, 114, 402⟩, ⟨127, 115, 402⟩, ⟨1, 115, 401⟩,
      ⟨127, 116, 401⟩, ⟨1, 116, 400⟩, ⟨127, 117, 400⟩, ⟨1, 117, 399⟩,
      ⟨127, 118, 399⟩, ⟨1, 118, 398⟩, ⟨127, 119, 398⟩, ⟨1, 119, 397⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1561566511905673421723895224781 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 120, 397⟩, ⟨1, 120, 396⟩, ⟨127, 121, 396⟩, ⟨1, 121, 395⟩,
      ⟨127, 122, 395⟩, ⟨1, 122, 394⟩, ⟨127, 123, 394⟩, ⟨1, 123, 393⟩,
      ⟨127, 124, 393⟩, ⟨1, 124, 392⟩, ⟨127, 125, 392⟩, ⟨1, 125, 391⟩,
      ⟨127, 126, 391⟩, ⟨1, 126, 390⟩, ⟨127, 127, 390⟩, ⟨1, 127, 389⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
