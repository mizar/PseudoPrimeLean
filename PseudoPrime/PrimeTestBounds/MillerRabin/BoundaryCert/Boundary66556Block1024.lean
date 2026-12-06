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

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65664 through 65788.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 60367538664132152757474679 := by
  have hc : boundaryPieceBlock 66556 65664 125 512 5 = 60367538664132152757474679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65789 through 65791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (65789 + i + 1) *
      refinedSplineSample (66556 - (65789 + i) + 1)) = 1954671408546026484491341 := by
  have hc : boundaryPieceBlock 66556 65789 3 512 4 = 1954671408546026484491341 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65791. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 62322210072678179241966020 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65792 through 65916.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (65792 + i + 1) *
      refinedSplineSample (66556 - (65792 + i) + 1)) = 99576198765281667270370084 := by
  have hc : boundaryPieceBlock 66556 65792 125 513 4 = 99576198765281667270370084 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65916. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 161898408837959846512336104 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65917 through 65919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (65917 + i + 1) *
      refinedSplineSample (66556 - (65917 + i) + 1)) = 2747849477388518017381520 := by
  have hc : boundaryPieceBlock 66556 65917 3 513 3 = 2747849477388518017381520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65919. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 164646258315348364529717624 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65920 through 66044.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (65920 + i + 1) *
      refinedSplineSample (66556 - (65920 + i) + 1)) = 120350108166222913091259498 := by
  have hc : boundaryPieceBlock 66556 65920 125 514 3 = 120350108166222913091259498 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66044. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 284996366481571277620977122 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66045 through 66047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (66045 + i + 1) *
      refinedSplineSample (66556 - (66045 + i) + 1)) = 2881996192316919188334147 := by
  have hc : boundaryPieceBlock 66556 66045 3 514 2 = 2881996192316919188334147 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66047. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 287878362673888196809311269 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66048 through 66172.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (66048 + i + 1) *
      refinedSplineSample (66556 - (66048 + i) + 1)) = 103342527305295226111160924 := by
  have hc : boundaryPieceBlock 66556 66048 125 515 2 = 103342527305295226111160924 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66172. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 391220889979183422920472193 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66173 through 66175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (66173 + i + 1) *
      refinedSplineSample (66556 - (66173 + i) + 1)) = 2010189625509398032687999 := by
  have hc : boundaryPieceBlock 66556 66173 3 515 1 = 2010189625509398032687999 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66175. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 393231079604692820953160192 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66176 through 66300.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (66176 + i + 1) *
      refinedSplineSample (66556 - (66176 + i) + 1)) = 75622460499866632547604307 := by
  have hc : boundaryPieceBlock 66556 66176 125 516 1 = 75622460499866632547604307 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66300. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 468853540104559453500764499 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66301 through 66303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (66301 + i + 1) *
      refinedSplineSample (66556 - (66301 + i) + 1)) = 1090094125421440368011282 := by
  have hc : boundaryPieceBlock 66556 66301 3 516 0 = 1090094125421440368011282 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66303. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 469943634229980893868775781 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 253 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66304 through 66556.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 253, refinedSplineSample (66304 + i + 1) *
      refinedSplineSample (66556 - (66304 + i) + 1)) = -269253720675659568270200928 := by
  have hc : boundaryPieceBlock 66556 66304 253 517 0 = -269253720675659568270200928 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66556. -/
private theorem through10 : (∑ i ∈ Finset.range 893, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 200689913554321325598574853 := by
  rw [show (893 : ℕ) = 640 + 253 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 65664 through 66556.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_1024 :
    (∑ i ∈ Finset.range 893, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66556 - (65664 + i) + 1)) = 200689913554321325598574853 :=
  through10

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
