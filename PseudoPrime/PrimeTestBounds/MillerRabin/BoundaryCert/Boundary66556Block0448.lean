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
/-- Exact signed convolution for coefficient 66556 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66556 - (28800 + i) + 1)) = 635333998239602339529610579428799 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 224, 293⟩, ⟨3, 224, 292⟩, ⟨125, 225, 292⟩, ⟨3, 225, 291⟩,
      ⟨125, 226, 291⟩, ⟨3, 226, 290⟩, ⟨125, 227, 290⟩, ⟨3, 227, 289⟩,
      ⟨125, 228, 289⟩, ⟨3, 228, 288⟩, ⟨125, 229, 288⟩, ⟨3, 229, 287⟩,
      ⟨125, 230, 287⟩, ⟨3, 230, 286⟩, ⟨125, 231, 286⟩, ⟨3, 231, 285⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66556 - (29824 + i) + 1)) = 688838274626462531256950315262460 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 232, 285⟩, ⟨3, 232, 284⟩, ⟨125, 233, 284⟩, ⟨3, 233, 283⟩,
      ⟨125, 234, 283⟩, ⟨3, 234, 282⟩, ⟨125, 235, 282⟩, ⟨3, 235, 281⟩,
      ⟨125, 236, 281⟩, ⟨3, 236, 280⟩, ⟨125, 237, 280⟩, ⟨3, 237, 279⟩,
      ⟨125, 238, 279⟩, ⟨3, 238, 278⟩, ⟨125, 239, 278⟩, ⟨3, 239, 277⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66556 - (30848 + i) + 1)) = 727842055404043717643092971391132 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 240, 277⟩, ⟨3, 240, 276⟩, ⟨125, 241, 276⟩, ⟨3, 241, 275⟩,
      ⟨125, 242, 275⟩, ⟨3, 242, 274⟩, ⟨125, 243, 274⟩, ⟨3, 243, 273⟩,
      ⟨125, 244, 273⟩, ⟨3, 244, 272⟩, ⟨125, 245, 272⟩, ⟨3, 245, 271⟩,
      ⟨125, 246, 271⟩, ⟨3, 246, 270⟩, ⟨125, 247, 270⟩, ⟨3, 247, 269⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66556 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66556_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66556 - (31872 + i) + 1)) = 750842984620045893042466919977941 := by
  apply boundary_partition_check_eq
    (rows := [⟨125, 248, 269⟩, ⟨3, 248, 268⟩, ⟨125, 249, 268⟩, ⟨3, 249, 267⟩,
      ⟨125, 250, 267⟩, ⟨3, 250, 266⟩, ⟨125, 251, 266⟩, ⟨3, 251, 265⟩,
      ⟨125, 252, 265⟩, ⟨3, 252, 264⟩, ⟨125, 253, 264⟩, ⟨3, 253, 263⟩,
      ⟨125, 254, 263⟩, ⟨3, 254, 262⟩, ⟨125, 255, 262⟩, ⟨3, 255, 261⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
