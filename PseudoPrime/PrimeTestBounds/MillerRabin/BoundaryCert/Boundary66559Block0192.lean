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
/-- Exact signed convolution for coefficient 66559 on indices 24704 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_192 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66559 - (24704 + i) + 1)) = 717684154330297484994004845805357 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 192, 325⟩, ⟨128, 193, 324⟩, ⟨128, 194, 323⟩, ⟨128, 195, 322⟩,
      ⟨128, 196, 321⟩, ⟨128, 197, 320⟩, ⟨128, 198, 319⟩, ⟨128, 199, 318⟩,
      ⟨128, 200, 317⟩, ⟨128, 201, 316⟩, ⟨128, 202, 315⟩, ⟨128, 203, 314⟩,
      ⟨128, 204, 313⟩, ⟨128, 205, 312⟩, ⟨128, 206, 311⟩, ⟨128, 207, 310⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 26752 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_208 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66559 - (26752 + i) + 1)) = 1062166021716834564042130913984531 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 208, 309⟩, ⟨128, 209, 308⟩, ⟨128, 210, 307⟩, ⟨128, 211, 306⟩,
      ⟨128, 212, 305⟩, ⟨128, 213, 304⟩, ⟨128, 214, 303⟩, ⟨128, 215, 302⟩,
      ⟨128, 216, 301⟩, ⟨128, 217, 300⟩, ⟨128, 218, 299⟩, ⟨128, 219, 298⟩,
      ⟨128, 220, 297⟩, ⟨128, 221, 296⟩, ⟨128, 222, 295⟩, ⟨128, 223, 294⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 28800 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_224 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66559 - (28800 + i) + 1)) = 1324255126787168019359797623865114 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 224, 293⟩, ⟨128, 225, 292⟩, ⟨128, 226, 291⟩, ⟨128, 227, 290⟩,
      ⟨128, 228, 289⟩, ⟨128, 229, 288⟩, ⟨128, 230, 287⟩, ⟨128, 231, 286⟩,
      ⟨128, 232, 285⟩, ⟨128, 233, 284⟩, ⟨128, 234, 283⟩, ⟨128, 235, 282⟩,
      ⟨128, 236, 281⟩, ⟨128, 237, 280⟩, ⟨128, 238, 279⟩, ⟨128, 239, 278⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66559 on indices 30848 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66559_block_240 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66559 - (30848 + i) + 1)) = 1478857265721452364792849999070192 := by
  apply boundary_partition_check_eq
    (rows := [⟨128, 240, 277⟩, ⟨128, 241, 276⟩, ⟨128, 242, 275⟩, ⟨128, 243, 274⟩,
      ⟨128, 244, 273⟩, ⟨128, 245, 272⟩, ⟨128, 246, 271⟩, ⟨128, 247, 270⟩,
      ⟨128, 248, 269⟩, ⟨128, 249, 268⟩, ⟨128, 250, 267⟩, ⟨128, 251, 266⟩,
      ⟨128, 252, 265⟩, ⟨128, 253, 264⟩, ⟨128, 254, 263⟩, ⟨128, 255, 262⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
