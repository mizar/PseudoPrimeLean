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
/-- Exact signed convolution for coefficient 66559 on indices 41088 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_320 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 478875879693627831296686327054772 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 320, 197⟩, ⟨128, 321, 196⟩, ⟨128, 322, 195⟩, ⟨128, 323, 194⟩,
      ⟨128, 324, 193⟩, ⟨128, 325, 192⟩, ⟨128, 326, 191⟩, ⟨128, 327, 190⟩,
      ⟨128, 328, 189⟩, ⟨128, 329, 188⟩, ⟨128, 330, 187⟩, ⟨128, 331, 186⟩,
      ⟨128, 332, 185⟩, ⟨128, 333, 184⟩, ⟨128, 334, 183⟩, ⟨128, 335, 182⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 43136 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_336 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66559 - (43136 + i) + 1)) = 150908048072000572346908314185540 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 336, 181⟩, ⟨128, 337, 180⟩, ⟨128, 338, 179⟩, ⟨128, 339, 178⟩,
      ⟨128, 340, 177⟩, ⟨128, 341, 176⟩, ⟨128, 342, 175⟩, ⟨128, 343, 174⟩,
      ⟨128, 344, 173⟩, ⟨128, 345, 172⟩, ⟨128, 346, 171⟩, ⟨128, 347, 170⟩,
      ⟨128, 348, 169⟩, ⟨128, 349, 168⟩, ⟨128, 350, 167⟩, ⟨128, 351, 166⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 45184 through 47231.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_352 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66559 - (45184 + i) + 1)) = -2870601110151836497844273023052 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 352, 165⟩, ⟨128, 353, 164⟩, ⟨128, 354, 163⟩, ⟨128, 355, 162⟩,
      ⟨128, 356, 161⟩, ⟨128, 357, 160⟩, ⟨128, 358, 159⟩, ⟨128, 359, 158⟩,
      ⟨128, 360, 157⟩, ⟨128, 361, 156⟩, ⟨128, 362, 155⟩, ⟨128, 363, 154⟩,
      ⟨128, 364, 153⟩, ⟨128, 365, 152⟩, ⟨128, 366, 151⟩, ⟨128, 367, 150⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 47232 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_368 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66559 - (47232 + i) + 1)) = -10373118423653738821081371588459 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 368, 149⟩, ⟨128, 369, 148⟩, ⟨128, 370, 147⟩, ⟨128, 371, 146⟩,
      ⟨128, 372, 145⟩, ⟨128, 373, 144⟩, ⟨128, 374, 143⟩, ⟨128, 375, 142⟩,
      ⟨128, 376, 141⟩, ⟨128, 377, 140⟩, ⟨128, 378, 139⟩, ⟨128, 379, 138⟩,
      ⟨128, 380, 137⟩, ⟨128, 381, 136⟩, ⟨128, 382, 135⟩, ⟨128, 383, 134⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
