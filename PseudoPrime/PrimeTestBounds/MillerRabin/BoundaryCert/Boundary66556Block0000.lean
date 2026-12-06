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

-- Reduction traverses 253 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 0 through 252.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 253, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = -269253720675659568270200928 := by
  have hc : boundaryPieceBlock 66556 0 253 0 517 = -269253720675659568270200928 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 253 through 255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (253 + i + 1) *
      refinedSplineSample (66556 - (253 + i) + 1)) = 1090094125421440368011282 := by
  have hc : boundaryPieceBlock 66556 253 3 0 516 = 1090094125421440368011282 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 255. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = -268163626550238127902189646 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 256 through 380.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (256 + i + 1) *
      refinedSplineSample (66556 - (256 + i) + 1)) = 75622460499866632547604307 := by
  have hc : boundaryPieceBlock 66556 256 125 1 516 = 75622460499866632547604307 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 380. -/
private theorem through2 : (∑ i ∈ Finset.range 381, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = -192541166050371495354585339 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 381 through 383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (381 + i + 1) *
      refinedSplineSample (66556 - (381 + i) + 1)) = 2010189625509398032687999 := by
  have hc : boundaryPieceBlock 66556 381 3 1 515 = 2010189625509398032687999 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 383. -/
private theorem through3 : (∑ i ∈ Finset.range 384, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = -190530976424862097321897340 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 384 through 508.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (384 + i + 1) *
      refinedSplineSample (66556 - (384 + i) + 1)) = 103342527305295226111160924 := by
  have hc : boundaryPieceBlock 66556 384 125 2 515 = 103342527305295226111160924 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 508. -/
private theorem through4 : (∑ i ∈ Finset.range 509, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = -87188449119566871210736416 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 509 through 511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (509 + i + 1) *
      refinedSplineSample (66556 - (509 + i) + 1)) = 2881996192316919188334147 := by
  have hc : boundaryPieceBlock 66556 509 3 2 514 = 2881996192316919188334147 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 511. -/
private theorem through5 : (∑ i ∈ Finset.range 512, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = -84306452927249952022402269 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 512 through 636.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (512 + i + 1) *
      refinedSplineSample (66556 - (512 + i) + 1)) = 120350108166222913091259498 := by
  have hc : boundaryPieceBlock 66556 512 125 3 514 = 120350108166222913091259498 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 636. -/
private theorem through6 : (∑ i ∈ Finset.range 637, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 36043655238972961068857229 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 637 through 639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (637 + i + 1) *
      refinedSplineSample (66556 - (637 + i) + 1)) = 2747849477388518017381520 := by
  have hc : boundaryPieceBlock 66556 637 3 3 513 = 2747849477388518017381520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 639. -/
private theorem through7 : (∑ i ∈ Finset.range 640, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 38791504716361479086238749 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 640 through 764.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (640 + i + 1) *
      refinedSplineSample (66556 - (640 + i) + 1)) = 99576198765281667270370084 := by
  have hc : boundaryPieceBlock 66556 640 125 4 513 = 99576198765281667270370084 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 764. -/
private theorem through8 : (∑ i ∈ Finset.range 765, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 138367703481643146356608833 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 765 through 767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (765 + i + 1) *
      refinedSplineSample (66556 - (765 + i) + 1)) = 1954671408546026484491341 := by
  have hc : boundaryPieceBlock 66556 765 3 4 512 = 1954671408546026484491341 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 767. -/
private theorem through9 : (∑ i ∈ Finset.range 768, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 140322374890189172841100174 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 768 through 892.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (768 + i + 1) *
      refinedSplineSample (66556 - (768 + i) + 1)) = 60367538664132152757474679 := by
  have hc : boundaryPieceBlock 66556 768 125 5 512 = 60367538664132152757474679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 892. -/
private theorem through10 : (∑ i ∈ Finset.range 893, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 200689913554321325598574853 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 893 through 895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (893 + i + 1) *
      refinedSplineSample (66556 - (893 + i) + 1)) = 918774158264382739956377 := by
  have hc : boundaryPieceBlock 66556 893 3 5 511 = 918774158264382739956377 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 895. -/
private theorem through11 : (∑ i ∈ Finset.range 896, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 201608687712585708338531230 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 896 through 1020.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (896 + i + 1) *
      refinedSplineSample (66556 - (896 + i) + 1)) = 15546912514160419506152857 := by
  have hc : boundaryPieceBlock 66556 896 125 6 511 = 15546912514160419506152857 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1020. -/
private theorem through12 : (∑ i ∈ Finset.range 1021, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 217155600226746127844684087 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1021 through 1023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (1021 + i + 1) *
      refinedSplineSample (66556 - (1021 + i) + 1)) = -162909728977928488215706 := by
  have hc : boundaryPieceBlock 66556 1021 3 6 510 = -162909728977928488215706 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1023. -/
private theorem through13 : (∑ i ∈ Finset.range 1024, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 216992690497768199356468381 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1024 through 1148.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (1024 + i + 1) *
      refinedSplineSample (66556 - (1024 + i) + 1)) = -26774184849945445186321946 := by
  have hc : boundaryPieceBlock 66556 1024 125 7 510 = -26774184849945445186321946 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1148. -/
private theorem through14 : (∑ i ∈ Finset.range 1149, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 190218505647822754170146435 := by
  rw [show (1149 : ℕ) = 1024 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1149 through 1151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (1149 + i + 1) *
      refinedSplineSample (66556 - (1149 + i) + 1)) = -1083237693529802679367169 := by
  have hc : boundaryPieceBlock 66556 1149 3 7 509 = -1083237693529802679367169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1151. -/
private theorem through15 : (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 189135267954292951490779266 := by
  rw [show (1152 : ℕ) = 1149 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 0 through 1151.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_0 :
    (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66556 - (0 + i) + 1)) = 189135267954292951490779266 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
