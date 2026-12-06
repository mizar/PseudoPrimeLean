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
/-- Exact signed convolution for coefficient 66558 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 635354870630687724101929033734643 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 224, 293⟩, ⟨1, 224, 292⟩, ⟨127, 225, 292⟩, ⟨1, 225, 291⟩,
      ⟨127, 226, 291⟩, ⟨1, 226, 290⟩, ⟨127, 227, 290⟩, ⟨1, 227, 289⟩,
      ⟨127, 228, 289⟩, ⟨1, 228, 288⟩, ⟨127, 229, 288⟩, ⟨1, 229, 287⟩,
      ⟨127, 230, 287⟩, ⟨1, 230, 286⟩, ⟨127, 231, 286⟩, ⟨1, 231, 285⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66558 - (29824 + i) + 1)) = 688872648648253361038432123766831 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 232, 285⟩, ⟨1, 232, 284⟩, ⟨127, 233, 284⟩, ⟨1, 233, 283⟩,
      ⟨127, 234, 283⟩, ⟨1, 234, 282⟩, ⟨127, 235, 282⟩, ⟨1, 235, 281⟩,
      ⟨127, 236, 281⟩, ⟨1, 236, 280⟩, ⟨127, 237, 280⟩, ⟨1, 237, 279⟩,
      ⟨127, 238, 279⟩, ⟨1, 238, 278⟩, ⟨127, 239, 278⟩, ⟨1, 239, 277⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66558 - (30848 + i) + 1)) = 727891458769161346004262482342906 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 240, 277⟩, ⟨1, 240, 276⟩, ⟨127, 241, 276⟩, ⟨1, 241, 275⟩,
      ⟨127, 242, 275⟩, ⟨1, 242, 274⟩, ⟨127, 243, 274⟩, ⟨1, 243, 273⟩,
      ⟨127, 244, 273⟩, ⟨1, 244, 272⟩, ⟨127, 245, 272⟩, ⟨1, 245, 271⟩,
      ⟨127, 246, 271⟩, ⟨1, 246, 270⟩, ⟨127, 247, 270⟩, ⟨1, 247, 269⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66558 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66558_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66558 - (31872 + i) + 1)) = 750908410086819117920020423586220 := by
  apply boundary_partition_check_eq
    (rows := [⟨127, 248, 269⟩, ⟨1, 248, 268⟩, ⟨127, 249, 268⟩, ⟨1, 249, 267⟩,
      ⟨127, 250, 267⟩, ⟨1, 250, 266⟩, ⟨127, 251, 266⟩, ⟨1, 251, 265⟩,
      ⟨127, 252, 265⟩, ⟨1, 252, 264⟩, ⟨127, 253, 264⟩, ⟨1, 253, 263⟩,
      ⟨127, 254, 263⟩, ⟨1, 254, 262⟩, ⟨127, 255, 262⟩, ⟨1, 255, 261⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
