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
/-- Exact signed convolution for coefficient 66557 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66557 - (28800 + i) + 1)) = 635344436937942573992068008448416 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 224, 293⟩, ⟨2, 224, 292⟩, ⟨126, 225, 292⟩, ⟨2, 225, 291⟩,
      ⟨126, 226, 291⟩, ⟨2, 226, 290⟩, ⟨126, 227, 290⟩, ⟨2, 227, 289⟩,
      ⟨126, 228, 289⟩, ⟨2, 228, 288⟩, ⟨126, 229, 288⟩, ⟨2, 229, 287⟩,
      ⟨126, 230, 287⟩, ⟨2, 230, 286⟩, ⟨126, 231, 286⟩, ⟨2, 231, 285⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 29824 through 30847.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_464 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (29824 + i + 1) *
      refinedSplineSample (66557 - (29824 + i) + 1)) = 688855464367239592750000806617239 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 232, 285⟩, ⟨2, 232, 284⟩, ⟨126, 233, 284⟩, ⟨2, 233, 283⟩,
      ⟨126, 234, 283⟩, ⟨2, 234, 282⟩, ⟨126, 235, 282⟩, ⟨2, 235, 281⟩,
      ⟨126, 236, 281⟩, ⟨2, 236, 280⟩, ⟨126, 237, 280⟩, ⟨2, 237, 279⟩,
      ⟨126, 238, 279⟩, ⟨2, 238, 278⟩, ⟨126, 239, 278⟩, ⟨2, 239, 277⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 727866759962272268464761609789858 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 240, 277⟩, ⟨2, 240, 276⟩, ⟨126, 241, 276⟩, ⟨2, 241, 275⟩,
      ⟨126, 242, 275⟩, ⟨2, 242, 274⟩, ⟨126, 243, 274⟩, ⟨2, 243, 273⟩,
      ⟨126, 244, 273⟩, ⟨2, 244, 272⟩, ⟨126, 245, 272⟩, ⟨2, 245, 271⟩,
      ⟨126, 246, 271⟩, ⟨2, 246, 270⟩, ⟨126, 247, 270⟩, ⟨2, 247, 269⟩])
  decide +kernel

-- The partition check traverses at most sixteen piece-local sample lists.
set_option maxRecDepth 4096 in
/-- Exact signed convolution for coefficient 66557 on indices 31872 through 32895.
The boundary certificate combines this interval with the other independent blocks. -/
public theorem boundary_coeff_66557_block_496 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (31872 + i + 1) *
      refinedSplineSample (66557 - (31872 + i) + 1)) = 750875700327767914342483379340402 := by
  apply boundary_partition_check_eq
    (rows := [⟨126, 248, 269⟩, ⟨2, 248, 268⟩, ⟨126, 249, 268⟩, ⟨2, 249, 267⟩,
      ⟨126, 250, 267⟩, ⟨2, 250, 266⟩, ⟨126, 251, 266⟩, ⟨2, 251, 265⟩,
      ⟨126, 252, 265⟩, ⟨2, 252, 264⟩, ⟨126, 253, 264⟩, ⟨2, 253, 263⟩,
      ⟨126, 254, 263⟩, ⟨2, 254, 262⟩, ⟨126, 255, 262⟩, ⟨2, 255, 261⟩])
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
