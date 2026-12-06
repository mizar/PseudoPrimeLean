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
/-- Exact signed convolution for coefficient 66556 on indices 41088 through 42111.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_640 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66556 - (41088 + i) + 1)) = 286997480410711504963105414832592 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 320, 197⟩, ⟨3, 320, 196⟩, ⟨125, 321, 196⟩, ⟨3, 321, 195⟩,
      ⟨125, 322, 195⟩, ⟨3, 322, 194⟩, ⟨125, 323, 194⟩, ⟨3, 323, 193⟩,
      ⟨125, 324, 193⟩, ⟨3, 324, 192⟩, ⟨125, 325, 192⟩, ⟨3, 325, 191⟩,
      ⟨125, 326, 191⟩, ⟨3, 326, 190⟩, ⟨125, 327, 190⟩, ⟨3, 327, 189⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66556 - (42112 + i) + 1)) = 191355795319083188901513204889926 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 328, 189⟩, ⟨3, 328, 188⟩, ⟨125, 329, 188⟩, ⟨3, 329, 187⟩,
      ⟨125, 330, 187⟩, ⟨3, 330, 186⟩, ⟨125, 331, 186⟩, ⟨3, 331, 185⟩,
      ⟨125, 332, 185⟩, ⟨3, 332, 184⟩, ⟨125, 333, 184⟩, ⟨3, 333, 183⟩,
      ⟨125, 334, 183⟩, ⟨3, 334, 182⟩, ⟨125, 335, 182⟩, ⟨3, 335, 181⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66556 - (43136 + i) + 1)) = 106915441914139370427065528755172 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 336, 181⟩, ⟨3, 336, 180⟩, ⟨125, 337, 180⟩, ⟨3, 337, 179⟩,
      ⟨125, 338, 179⟩, ⟨3, 338, 178⟩, ⟨125, 339, 178⟩, ⟨3, 339, 177⟩,
      ⟨125, 340, 177⟩, ⟨3, 340, 176⟩, ⟨125, 341, 176⟩, ⟨3, 341, 175⟩,
      ⟨125, 342, 175⟩, ⟨3, 342, 174⟩, ⟨125, 343, 174⟩, ⟨3, 343, 173⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66556 - (44160 + i) + 1)) = 43640947541680638198254176282601 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 344, 173⟩, ⟨3, 344, 172⟩, ⟨125, 345, 172⟩, ⟨3, 345, 171⟩,
      ⟨125, 346, 171⟩, ⟨3, 346, 170⟩, ⟨125, 347, 170⟩, ⟨3, 347, 169⟩,
      ⟨125, 348, 169⟩, ⟨3, 348, 168⟩, ⟨125, 349, 168⟩, ⟨3, 349, 167⟩,
      ⟨125, 350, 167⟩, ⟨3, 350, 166⟩, ⟨125, 351, 166⟩, ⟨3, 351, 165⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
