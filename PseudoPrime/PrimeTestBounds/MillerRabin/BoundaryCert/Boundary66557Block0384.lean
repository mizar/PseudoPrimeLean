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
/-- Exact signed convolution for coefficient 66557 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66557 - (24704 + i) + 1)) = 311581195939931016052420719618090 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 192, 325⟩, ⟨2, 192, 324⟩, ⟨126, 193, 324⟩, ⟨2, 193, 323⟩,
      ⟨126, 194, 323⟩, ⟨2, 194, 322⟩, ⟨126, 195, 322⟩, ⟨2, 195, 321⟩,
      ⟨126, 196, 321⟩, ⟨2, 196, 320⟩, ⟨126, 197, 320⟩, ⟨2, 197, 319⟩,
      ⟨126, 198, 319⟩, ⟨2, 198, 318⟩, ⟨126, 199, 318⟩, ⟨2, 199, 317⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 406119885741481593942252578699906 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 200, 317⟩, ⟨2, 200, 316⟩, ⟨126, 201, 316⟩, ⟨2, 201, 315⟩,
      ⟨126, 202, 315⟩, ⟨2, 202, 314⟩, ⟨126, 203, 314⟩, ⟨2, 203, 313⟩,
      ⟨126, 204, 313⟩, ⟨2, 204, 312⟩, ⟨126, 205, 312⟩, ⟨2, 205, 311⟩,
      ⟨126, 206, 311⟩, ⟨2, 206, 310⟩, ⟨126, 207, 310⟩, ⟨2, 207, 309⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 492723091377586759880752663809968 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 208, 309⟩, ⟨2, 208, 308⟩, ⟨126, 209, 308⟩, ⟨2, 209, 307⟩,
      ⟨126, 210, 307⟩, ⟨2, 210, 306⟩, ⟨126, 211, 306⟩, ⟨2, 211, 305⟩,
      ⟨126, 212, 305⟩, ⟨2, 212, 304⟩, ⟨126, 213, 304⟩, ⟨2, 213, 303⟩,
      ⟨126, 214, 303⟩, ⟨2, 214, 302⟩, ⟨126, 215, 302⟩, ⟨2, 215, 301⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 569433411707762895766951109842520 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 216, 301⟩, ⟨2, 216, 300⟩, ⟨126, 217, 300⟩, ⟨2, 217, 299⟩,
      ⟨126, 218, 299⟩, ⟨2, 218, 298⟩, ⟨126, 219, 298⟩, ⟨2, 219, 297⟩,
      ⟨126, 220, 297⟩, ⟨2, 220, 296⟩, ⟨126, 221, 296⟩, ⟨2, 221, 295⟩,
      ⟨126, 222, 295⟩, ⟨2, 222, 294⟩, ⟨126, 223, 294⟩, ⟨2, 223, 293⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
