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
/-- Exact signed convolution for coefficient 66558 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 311576008543809396138744577906587 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 192, 325⟩, ⟨1, 192, 324⟩, ⟨127, 193, 324⟩, ⟨1, 193, 323⟩,
      ⟨127, 194, 323⟩, ⟨1, 194, 322⟩, ⟨127, 195, 322⟩, ⟨1, 195, 321⟩,
      ⟨127, 196, 321⟩, ⟨1, 196, 320⟩, ⟨127, 197, 320⟩, ⟨1, 197, 319⟩,
      ⟨127, 198, 319⟩, ⟨1, 198, 318⟩, ⟨127, 199, 318⟩, ⟨1, 199, 317⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66558 - (25728 + i) + 1)) = 406116612423205816784396177752159 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 200, 317⟩, ⟨1, 200, 316⟩, ⟨127, 201, 316⟩, ⟨1, 201, 315⟩,
      ⟨127, 202, 315⟩, ⟨1, 202, 314⟩, ⟨127, 203, 314⟩, ⟨1, 203, 313⟩,
      ⟨127, 204, 313⟩, ⟨1, 204, 312⟩, ⟨127, 205, 312⟩, ⟨1, 205, 311⟩,
      ⟨127, 206, 311⟩, ⟨1, 206, 310⟩, ⟨127, 207, 310⟩, ⟨1, 207, 309⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66558 - (26752 + i) + 1)) = 492723169761880276152251140850248 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 208, 309⟩, ⟨1, 208, 308⟩, ⟨127, 209, 308⟩, ⟨1, 209, 307⟩,
      ⟨127, 210, 307⟩, ⟨1, 210, 306⟩, ⟨127, 211, 306⟩, ⟨1, 211, 305⟩,
      ⟨127, 212, 305⟩, ⟨1, 212, 304⟩, ⟨127, 213, 304⟩, ⟨1, 213, 303⟩,
      ⟨127, 214, 303⟩, ⟨1, 214, 302⟩, ⟨127, 215, 302⟩, ⟨1, 215, 301⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66558 - (27776 + i) + 1)) = 569438096828273661264317494290256 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 216, 301⟩, ⟨1, 216, 300⟩, ⟨127, 217, 300⟩, ⟨1, 217, 299⟩,
      ⟨127, 218, 299⟩, ⟨1, 218, 298⟩, ⟨127, 219, 298⟩, ⟨1, 219, 297⟩,
      ⟨127, 220, 297⟩, ⟨1, 220, 296⟩, ⟨127, 221, 296⟩, ⟨1, 221, 295⟩,
      ⟨127, 222, 295⟩, ⟨1, 222, 294⟩, ⟨127, 223, 294⟩, ⟨1, 223, 293⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
