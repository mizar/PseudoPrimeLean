/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # A finite convolution block at the spline boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65664 through 65791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 61277336061259219366518455 := by
  have hc : boundaryPieceBlock 66559 65664 128 512 5 = 61277336061259219366518455 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65792 through 65919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (65792 + i + 1) *
      refinedSplineSample (66559 - (65792 + i) + 1)) = 101515998355199801744727369 := by
  have hc : boundaryPieceBlock 66559 65792 128 513 4 = 101515998355199801744727369 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65919. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 162793334416459021111245824 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65920 through 66047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (65920 + i + 1) *
      refinedSplineSample (66559 - (65920 + i) + 1)) = 123079928277989072216221466 := by
  have hc : boundaryPieceBlock 66559 65920 128 514 3 = 123079928277989072216221466 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66047. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 285873262694448093327467290 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66048 through 66175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (66048 + i + 1) *
      refinedSplineSample (66559 - (66048 + i) + 1)) = 106208964317506163047999247 := by
  have hc : boundaryPieceBlock 66559 66048 128 515 2 = 106208964317506163047999247 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66175. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 392082227011954256375466537 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66176 through 66303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (66176 + i + 1) *
      refinedSplineSample (66559 - (66176 + i) + 1)) = 77621274653800538629571754 := by
  have hc : boundaryPieceBlock 66559 66176 128 516 1 = 77621274653800538629571754 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66303. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 469703501665754795005038291 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 256 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66304 through 66559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 256, refinedSplineSample (66304 + i + 1) *
      refinedSplineSample (66559 - (66304 + i) + 1)) = -268124345950645999153384151 := by
  have hc : boundaryPieceBlock 66559 66304 256 517 0 = -268124345950645999153384151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66559. -/
private theorem through5 : (∑ i ∈ Finset.range 896, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 201579155715108795851654140 := by
  rw [show (896 : ℕ) = 640 + 256 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 65664 through 66559.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_512 :
    (∑ i ∈ Finset.range 896, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66559 - (65664 + i) + 1)) = 201579155715108795851654140 :=
  through5

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
