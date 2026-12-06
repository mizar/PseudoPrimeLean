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
/-- Exact signed convolution for coefficient 66556 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66556 - (24704 + i) + 1)) = 311586380730853608588690295332681 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 192, 325⟩, ⟨3, 192, 324⟩, ⟨125, 193, 324⟩, ⟨3, 193, 323⟩,
      ⟨125, 194, 323⟩, ⟨3, 194, 322⟩, ⟨125, 195, 322⟩, ⟨3, 195, 321⟩,
      ⟨125, 196, 321⟩, ⟨3, 196, 320⟩, ⟨125, 197, 320⟩, ⟨3, 197, 319⟩,
      ⟨125, 198, 319⟩, ⟨3, 198, 318⟩, ⟨125, 199, 318⟩, ⟨3, 199, 317⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66556 - (25728 + i) + 1)) = 406123155742686411264610794625288 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 200, 317⟩, ⟨3, 200, 316⟩, ⟨125, 201, 316⟩, ⟨3, 201, 315⟩,
      ⟨125, 202, 315⟩, ⟨3, 202, 314⟩, ⟨125, 203, 314⟩, ⟨3, 203, 313⟩,
      ⟨125, 204, 313⟩, ⟨3, 204, 312⟩, ⟨125, 205, 312⟩, ⟨3, 205, 311⟩,
      ⟨125, 206, 311⟩, ⟨3, 206, 310⟩, ⟨125, 207, 310⟩, ⟨3, 207, 309⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66556 - (26752 + i) + 1)) = 492723009085560319810712306407202 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 208, 309⟩, ⟨3, 208, 308⟩, ⟨125, 209, 308⟩, ⟨3, 209, 307⟩,
      ⟨125, 210, 307⟩, ⟨3, 210, 306⟩, ⟨125, 211, 306⟩, ⟨3, 211, 305⟩,
      ⟨125, 212, 305⟩, ⟨3, 212, 304⟩, ⟨125, 213, 304⟩, ⟨3, 213, 303⟩,
      ⟨125, 214, 303⟩, ⟨3, 214, 302⟩, ⟨125, 215, 302⟩, ⟨3, 215, 301⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 569428722116981935953163965443038 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 216, 301⟩, ⟨3, 216, 300⟩, ⟨125, 217, 300⟩, ⟨3, 217, 299⟩,
      ⟨125, 218, 299⟩, ⟨3, 218, 298⟩, ⟨125, 219, 298⟩, ⟨3, 219, 297⟩,
      ⟨125, 220, 297⟩, ⟨3, 220, 296⟩, ⟨125, 221, 296⟩, ⟨3, 221, 295⟩,
      ⟨125, 222, 295⟩, ⟨3, 222, 294⟩, ⟨125, 223, 294⟩, ⟨3, 223, 293⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
