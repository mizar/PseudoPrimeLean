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
/-- Exact signed convolution for coefficient 66557 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66557 - (41088 + i) + 1)) = 287087130197150622866593902708613 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 320, 197⟩, ⟨2, 320, 196⟩, ⟨126, 321, 196⟩, ⟨2, 321, 195⟩,
      ⟨126, 322, 195⟩, ⟨2, 322, 194⟩, ⟨126, 323, 194⟩, ⟨2, 323, 193⟩,
      ⟨126, 324, 193⟩, ⟨2, 324, 192⟩, ⟨126, 325, 192⟩, ⟨2, 325, 191⟩,
      ⟨126, 326, 191⟩, ⟨2, 326, 190⟩, ⟨126, 327, 190⟩, ⟨2, 327, 189⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66557 - (42112 + i) + 1)) = 191440340562984935256450870856907 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 328, 189⟩, ⟨2, 328, 188⟩, ⟨126, 329, 188⟩, ⟨2, 329, 187⟩,
      ⟨126, 330, 187⟩, ⟨2, 330, 186⟩, ⟨126, 331, 186⟩, ⟨2, 331, 185⟩,
      ⟨126, 332, 185⟩, ⟨2, 332, 184⟩, ⟨126, 333, 184⟩, ⟨2, 333, 183⟩,
      ⟨126, 334, 183⟩, ⟨2, 334, 182⟩, ⟨126, 335, 182⟩, ⟨2, 335, 181⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 106984977261025101061791618157513 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 336, 181⟩, ⟨2, 336, 180⟩, ⟨126, 337, 180⟩, ⟨2, 337, 179⟩,
      ⟨126, 338, 179⟩, ⟨2, 338, 178⟩, ⟨126, 339, 178⟩, ⟨2, 339, 177⟩,
      ⟨126, 340, 177⟩, ⟨2, 340, 176⟩, ⟨126, 341, 176⟩, ⟨2, 341, 175⟩,
      ⟨126, 342, 175⟩, ⟨2, 342, 174⟩, ⟨126, 343, 174⟩, ⟨2, 343, 173⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 43688594521267295963584255571555 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 344, 173⟩, ⟨2, 344, 172⟩, ⟨126, 345, 172⟩, ⟨2, 345, 171⟩,
      ⟨126, 346, 171⟩, ⟨2, 346, 170⟩, ⟨126, 347, 170⟩, ⟨2, 347, 169⟩,
      ⟨126, 348, 169⟩, ⟨2, 348, 168⟩, ⟨126, 349, 168⟩, ⟨2, 349, 167⟩,
      ⟨126, 350, 167⟩, ⟨2, 350, 166⟩, ⟨126, 351, 166⟩, ⟨2, 351, 165⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
