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
/-- Exact signed convolution for coefficient 66556 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66556 - (12416 + i) + 1)) = 87131221308396333391169653929 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 96, 421⟩, ⟨3, 96, 420⟩, ⟨125, 97, 420⟩, ⟨3, 97, 419⟩,
      ⟨125, 98, 419⟩, ⟨3, 98, 418⟩, ⟨125, 99, 418⟩, ⟨3, 99, 417⟩,
      ⟨125, 100, 417⟩, ⟨3, 100, 416⟩, ⟨125, 101, 416⟩, ⟨3, 101, 415⟩,
      ⟨125, 102, 415⟩, ⟨3, 102, 414⟩, ⟨125, 103, 414⟩, ⟨3, 103, 413⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -61322104086422307859341639814 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 104, 413⟩, ⟨3, 104, 412⟩, ⟨125, 105, 412⟩, ⟨3, 105, 411⟩,
      ⟨125, 106, 411⟩, ⟨3, 106, 410⟩, ⟨125, 107, 410⟩, ⟨3, 107, 409⟩,
      ⟨125, 108, 409⟩, ⟨3, 108, 408⟩, ⟨125, 109, 408⟩, ⟨3, 109, 407⟩,
      ⟨125, 110, 407⟩, ⟨3, 110, 406⟩, ⟨125, 111, 406⟩, ⟨3, 111, 405⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 368001924814210222753968679630 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 112, 405⟩, ⟨3, 112, 404⟩, ⟨125, 113, 404⟩, ⟨3, 113, 403⟩,
      ⟨125, 114, 403⟩, ⟨3, 114, 402⟩, ⟨125, 115, 402⟩, ⟨3, 115, 401⟩,
      ⟨125, 116, 401⟩, ⟨3, 116, 400⟩, ⟨125, 117, 400⟩, ⟨3, 117, 399⟩,
      ⟨125, 118, 399⟩, ⟨3, 118, 398⟩, ⟨125, 119, 398⟩, ⟨3, 119, 397⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1561717902530344082362315165022 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 120, 397⟩, ⟨3, 120, 396⟩, ⟨125, 121, 396⟩, ⟨3, 121, 395⟩,
      ⟨125, 122, 395⟩, ⟨3, 122, 394⟩, ⟨125, 123, 394⟩, ⟨3, 123, 393⟩,
      ⟨125, 124, 393⟩, ⟨3, 124, 392⟩, ⟨125, 125, 392⟩, ⟨3, 125, 391⟩,
      ⟨125, 126, 391⟩, ⟨3, 126, 390⟩, ⟨125, 127, 390⟩, ⟨3, 127, 389⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
