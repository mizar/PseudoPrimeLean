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
/-- Verify the signed convolution on indices 6272 through 6399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -145855773654435002663481445 := by
  have hc : boundaryPieceBlock 66559 6272 128 48 469 = -145855773654435002663481445 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6400 through 6527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (6400 + i + 1) *
      refinedSplineSample (66559 - (6400 + i) + 1)) = -147907836658097789365671181 := by
  have hc : boundaryPieceBlock 66559 6400 128 49 468 = -147907836658097789365671181 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6527. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -293763610312532792029152626 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6528 through 6655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (6528 + i + 1) *
      refinedSplineSample (66559 - (6528 + i) + 1)) = -130098861034745323169375642 := by
  have hc : boundaryPieceBlock 66559 6528 128 50 467 = -130098861034745323169375642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6655. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -423862471347278115198528268 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6656 through 6783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (6656 + i + 1) *
      refinedSplineSample (66559 - (6656 + i) + 1)) = -92209086601477822365793007 := by
  have hc : boundaryPieceBlock 66559 6656 128 51 466 = -92209086601477822365793007 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6783. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -516071557948755937564321275 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6784 through 6911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (6784 + i + 1) *
      refinedSplineSample (66559 - (6784 + i) + 1)) = -37430786307751956639055718 := by
  have hc : boundaryPieceBlock 66559 6784 128 52 465 = -37430786307751956639055718 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6911. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -553502344256507894203376993 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6912 through 7039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (6912 + i + 1) *
      refinedSplineSample (66559 - (6912 + i) + 1)) = 30485144607748318646195543 := by
  have hc : boundaryPieceBlock 66559 6912 128 53 464 = 30485144607748318646195543 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7039. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -523017199648759575557181450 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7040 through 7167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (7040 + i + 1) *
      refinedSplineSample (66559 - (7040 + i) + 1)) = 108884535460693570657384666 := by
  have hc : boundaryPieceBlock 66559 7040 128 54 463 = 108884535460693570657384666 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7167. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -414132664188066004899796784 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7168 through 7295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (7168 + i + 1) *
      refinedSplineSample (66559 - (7168 + i) + 1)) = 197371246421693482007331817 := by
  have hc : boundaryPieceBlock 66559 7168 128 55 462 = 197371246421693482007331817 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7295. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = -216761417766372522892464967 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7296 through 7423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66559 - (7296 + i) + 1)) = 281392508487018777722328509 := by
  have hc : boundaryPieceBlock 66559 7296 128 56 461 = 281392508487018777722328509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7423. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 64631090720646254829863542 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7424 through 7551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (7424 + i + 1) *
      refinedSplineSample (66559 - (7424 + i) + 1)) = 362508313459794866472286357 := by
  have hc : boundaryPieceBlock 66559 7424 128 57 460 = 362508313459794866472286357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7551. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 427139404180441121302149899 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7552 through 7679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (7552 + i + 1) *
      refinedSplineSample (66559 - (7552 + i) + 1)) = 458624604075688255415299265 := by
  have hc : boundaryPieceBlock 66559 7552 128 58 459 = 458624604075688255415299265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7679. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 885764008256129376717449164 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7680 through 7807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (7680 + i + 1) *
      refinedSplineSample (66559 - (7680 + i) + 1)) = 535377635661605917494565692 := by
  have hc : boundaryPieceBlock 66559 7680 128 59 458 = 535377635661605917494565692 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7807. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 1421141643917735294212014856 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7808 through 7935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (7808 + i + 1) *
      refinedSplineSample (66559 - (7808 + i) + 1)) = 598022887787779649980484558 := by
  have hc : boundaryPieceBlock 66559 7808 128 60 457 = 598022887787779649980484558 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7935. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 2019164531705514944192499414 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7936 through 8063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (7936 + i + 1) *
      refinedSplineSample (66559 - (7936 + i) + 1)) = 599790814339349866963724511 := by
  have hc : boundaryPieceBlock 66559 7936 128 61 456 = 599790814339349866963724511 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 8063. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 2618955346044864811156223925 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8064 through 8191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (8064 + i + 1) *
      refinedSplineSample (66559 - (8064 + i) + 1)) = 549044850397458356767303434 := by
  have hc : boundaryPieceBlock 66559 8064 128 62 455 = 549044850397458356767303434 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 8191. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 3168000196442323167923527359 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8192 through 8319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (8192 + i + 1) *
      refinedSplineSample (66559 - (8192 + i) + 1)) = 431901274249686285504328287 := by
  have hc : boundaryPieceBlock 66559 8192 128 63 454 = 431901274249686285504328287 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 8319. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 3599901470692009453427855646 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 6272 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_48 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66559 - (6272 + i) + 1)) = 3599901470692009453427855646 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
