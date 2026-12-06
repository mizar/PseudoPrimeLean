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
/-- Exact signed convolution for coefficient 66556 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 757152618350770752091801486504266 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 256, 261⟩, ⟨3, 256, 260⟩, ⟨125, 257, 260⟩, ⟨3, 257, 259⟩,
      ⟨125, 258, 259⟩, ⟨3, 258, 258⟩, ⟨125, 259, 258⟩, ⟨3, 259, 257⟩,
      ⟨125, 260, 257⟩, ⟨3, 260, 256⟩, ⟨125, 261, 256⟩, ⟨3, 261, 255⟩,
      ⟨125, 262, 255⟩, ⟨3, 262, 254⟩, ⟨125, 263, 254⟩, ⟨3, 263, 253⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66556 - (33920 + i) + 1)) = 746584860423961596717121789340656 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 264, 253⟩, ⟨3, 264, 252⟩, ⟨125, 265, 252⟩, ⟨3, 265, 251⟩,
      ⟨125, 266, 251⟩, ⟨3, 266, 250⟩, ⟨125, 267, 250⟩, ⟨3, 267, 249⟩,
      ⟨125, 268, 249⟩, ⟨3, 268, 248⟩, ⟨125, 269, 248⟩, ⟨3, 269, 247⟩,
      ⟨125, 270, 247⟩, ⟨3, 270, 246⟩, ⟨125, 271, 246⟩, ⟨3, 271, 245⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 34944 through 35967.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_544 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66556 - (34944 + i) + 1)) = 719446647532387758288643801344327 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 272, 245⟩, ⟨3, 272, 244⟩, ⟨125, 273, 244⟩, ⟨3, 273, 243⟩,
      ⟨125, 274, 243⟩, ⟨3, 274, 242⟩, ⟨125, 275, 242⟩, ⟨3, 275, 241⟩,
      ⟨125, 276, 241⟩, ⟨3, 276, 240⟩, ⟨125, 277, 240⟩, ⟨3, 277, 239⟩,
      ⟨125, 278, 239⟩, ⟨3, 278, 238⟩, ⟨125, 279, 238⟩, ⟨3, 279, 237⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 35968 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_560 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (35968 + i + 1) *
      refinedSplineSample (66556 - (35968 + i) + 1)) = 676595044352530384448411330091708 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 280, 237⟩, ⟨3, 280, 236⟩, ⟨125, 281, 236⟩, ⟨3, 281, 235⟩,
      ⟨125, 282, 235⟩, ⟨3, 282, 234⟩, ⟨125, 283, 234⟩, ⟨3, 283, 233⟩,
      ⟨125, 284, 233⟩, ⟨3, 284, 232⟩, ⟨125, 285, 232⟩, ⟨3, 285, 231⟩,
      ⟨125, 286, 231⟩, ⟨3, 286, 230⟩, ⟨125, 287, 230⟩, ⟨3, 287, 229⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
