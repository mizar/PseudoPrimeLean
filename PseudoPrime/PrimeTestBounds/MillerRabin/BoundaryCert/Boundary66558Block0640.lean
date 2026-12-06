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
/-- Exact signed convolution for coefficient 66558 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66558 - (41088 + i) + 1)) = 287176778735165942829012820511643 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 320, 197⟩, ⟨1, 320, 196⟩, ⟨127, 321, 196⟩, ⟨1, 321, 195⟩,
      ⟨127, 322, 195⟩, ⟨1, 322, 194⟩, ⟨127, 323, 194⟩, ⟨1, 323, 193⟩,
      ⟨127, 324, 193⟩, ⟨1, 324, 192⟩, ⟨127, 325, 192⟩, ⟨1, 325, 191⟩,
      ⟨127, 326, 191⟩, ⟨1, 326, 190⟩, ⟨127, 327, 190⟩, ⟨1, 327, 189⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 191524893351740641049292678410886 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 328, 189⟩, ⟨1, 328, 188⟩, ⟨127, 329, 188⟩, ⟨1, 329, 187⟩,
      ⟨127, 330, 187⟩, ⟨1, 330, 186⟩, ⟨127, 331, 186⟩, ⟨1, 331, 185⟩,
      ⟨127, 332, 185⟩, ⟨1, 332, 184⟩, ⟨127, 333, 184⟩, ⟨1, 333, 183⟩,
      ⟨127, 334, 183⟩, ⟨1, 334, 182⟩, ⟨127, 335, 182⟩, ⟨1, 335, 181⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66558 - (43136 + i) + 1)) = 107054528932461742299667076522652 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 336, 181⟩, ⟨1, 336, 180⟩, ⟨127, 337, 180⟩, ⟨1, 337, 179⟩,
      ⟨127, 338, 179⟩, ⟨1, 338, 178⟩, ⟨127, 339, 178⟩, ⟨1, 339, 177⟩,
      ⟨127, 340, 177⟩, ⟨1, 340, 176⟩, ⟨127, 341, 176⟩, ⟨1, 341, 175⟩,
      ⟨127, 342, 175⟩, ⟨1, 342, 174⟩, ⟨127, 343, 174⟩, ⟨1, 343, 173⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 43736262392018521795255414819360 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 344, 173⟩, ⟨1, 344, 172⟩, ⟨127, 345, 172⟩, ⟨1, 345, 171⟩,
      ⟨127, 346, 171⟩, ⟨1, 346, 170⟩, ⟨127, 347, 170⟩, ⟨1, 347, 169⟩,
      ⟨127, 348, 169⟩, ⟨1, 348, 168⟩, ⟨127, 349, 168⟩, ⟨1, 349, 167⟩,
      ⟨127, 350, 167⟩, ⟨1, 350, 166⟩, ⟨127, 351, 166⟩, ⟨1, 351, 165⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
