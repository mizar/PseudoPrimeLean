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
/-- Exact signed convolution for coefficient 66559 on indices 32896 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_256 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66559 - (32896 + i) + 1)) = 1504007797426218312105507578342530 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 256, 261⟩, ⟨128, 257, 260⟩, ⟨128, 258, 259⟩, ⟨128, 259, 258⟩,
      ⟨128, 260, 257⟩, ⟨128, 261, 256⟩, ⟨128, 262, 255⟩, ⟨128, 263, 254⟩,
      ⟨128, 264, 253⟩, ⟨128, 265, 252⟩, ⟨128, 266, 251⟩, ⟨128, 267, 250⟩,
      ⟨128, 268, 249⟩, ⟨128, 269, 248⟩, ⟨128, 270, 247⟩, ⟨128, 271, 246⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 34944 through 36991.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_272 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (34944 + i + 1) *
      refinedSplineSample (66559 - (34944 + i) + 1)) = 1396406311470149318584542698870398 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 272, 245⟩, ⟨128, 273, 244⟩, ⟨128, 274, 243⟩, ⟨128, 275, 242⟩,
      ⟨128, 276, 241⟩, ⟨128, 277, 240⟩, ⟨128, 278, 239⟩, ⟨128, 279, 238⟩,
      ⟨128, 280, 237⟩, ⟨128, 281, 236⟩, ⟨128, 282, 235⟩, ⟨128, 283, 234⟩,
      ⟨128, 284, 233⟩, ⟨128, 285, 232⟩, ⟨128, 286, 231⟩, ⟨128, 287, 230⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 36992 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_288 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66559 - (36992 + i) + 1)) = 1171202245868071951580519309008250 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 288, 229⟩, ⟨128, 289, 228⟩, ⟨128, 290, 227⟩, ⟨128, 291, 226⟩,
      ⟨128, 292, 225⟩, ⟨128, 293, 224⟩, ⟨128, 294, 223⟩, ⟨128, 295, 222⟩,
      ⟨128, 296, 221⟩, ⟨128, 297, 220⟩, ⟨128, 298, 219⟩, ⟨128, 299, 218⟩,
      ⟨128, 300, 217⟩, ⟨128, 301, 216⟩, ⟨128, 302, 215⟩, ⟨128, 303, 214⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 39040 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_304 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 855040078909268680342662473027375 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 304, 213⟩, ⟨128, 305, 212⟩, ⟨128, 306, 211⟩, ⟨128, 307, 210⟩,
      ⟨128, 308, 209⟩, ⟨128, 309, 208⟩, ⟨128, 310, 207⟩, ⟨128, 311, 206⟩,
      ⟨128, 312, 205⟩, ⟨128, 313, 204⟩, ⟨128, 314, 203⟩, ⟨128, 315, 202⟩,
      ⟨128, 316, 201⟩, ⟨128, 317, 200⟩, ⟨128, 318, 199⟩, ⟨128, 319, 198⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
