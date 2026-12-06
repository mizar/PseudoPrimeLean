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
/-- Verify the signed convolution on indices 51328 through 51455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 67207941095322226717509287042 := by
  have hc : boundaryPieceBlock 66559 51328 128 400 117 = 67207941095322226717509287042 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51456 through 51583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (51456 + i + 1) *
      refinedSplineSample (66559 - (51456 + i) + 1)) = 48317948334701726484676095505 := by
  have hc : boundaryPieceBlock 66559 51456 128 401 116 = 48317948334701726484676095505 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51583. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 115525889430023953202185382547 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51584 through 51711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (51584 + i + 1) *
      refinedSplineSample (66559 - (51584 + i) + 1)) = 31755438418702403485886878197 := by
  have hc : boundaryPieceBlock 66559 51584 128 402 115 = 31755438418702403485886878197 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51711. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 147281327848726356688072260744 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51712 through 51839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (51712 + i + 1) *
      refinedSplineSample (66559 - (51712 + i) + 1)) = 17801259942011852982475176759 := by
  have hc : boundaryPieceBlock 66559 51712 128 403 114 = 17801259942011852982475176759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51839. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 165082587790738209670547437503 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51840 through 51967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (51840 + i + 1) *
      refinedSplineSample (66559 - (51840 + i) + 1)) = 6596868524959093012158853886 := by
  have hc : boundaryPieceBlock 66559 51840 128 404 113 = 6596868524959093012158853886 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51967. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 171679456315697302682706291389 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51968 through 52095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (51968 + i + 1) *
      refinedSplineSample (66559 - (51968 + i) + 1)) = -1848107907371989618545032103 := by
  have hc : boundaryPieceBlock 66559 51968 128 405 112 = -1848107907371989618545032103 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52095. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 169831348408325313064161259286 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52096 through 52223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (52096 + i + 1) *
      refinedSplineSample (66559 - (52096 + i) + 1)) = -7640736626101511084698967000 := by
  have hc : boundaryPieceBlock 66559 52096 128 406 111 = -7640736626101511084698967000 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52223. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 162190611782223801979462292286 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52224 through 52351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (52224 + i + 1) *
      refinedSplineSample (66559 - (52224 + i) + 1)) = -10987959615910958195287690178 := by
  have hc : boundaryPieceBlock 66559 52224 128 407 110 = -10987959615910958195287690178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52351. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 151202652166312843784174602108 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52352 through 52479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66559 - (52352 + i) + 1)) = -12184875366876283120764886643 := by
  have hc : boundaryPieceBlock 66559 52352 128 408 109 = -12184875366876283120764886643 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52479. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 139017776799436560663409715465 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52480 through 52607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (52480 + i + 1) *
      refinedSplineSample (66559 - (52480 + i) + 1)) = -11591905132205257466600576679 := by
  have hc : boundaryPieceBlock 66559 52480 128 409 108 = -11591905132205257466600576679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52607. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 127425871667231303196809138786 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52608 through 52735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (52608 + i + 1) *
      refinedSplineSample (66559 - (52608 + i) + 1)) = -9609918785280039721619605530 := by
  have hc : boundaryPieceBlock 66559 52608 128 410 107 = -9609918785280039721619605530 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52735. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 117815952881951263475189533256 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52736 through 52863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (52736 + i + 1) *
      refinedSplineSample (66559 - (52736 + i) + 1)) = -6663965029724873024472068183 := by
  have hc : boundaryPieceBlock 66559 52736 128 411 106 = -6663965029724873024472068183 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52863. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 111151987852226390450717465073 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52864 through 52991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (52864 + i + 1) *
      refinedSplineSample (66559 - (52864 + i) + 1)) = -3164479724583398507474893572 := by
  have hc : boundaryPieceBlock 66559 52864 128 412 105 = -3164479724583398507474893572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52991. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 107987508127642991943242571501 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52992 through 53119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (52992 + i + 1) *
      refinedSplineSample (66559 - (52992 + i) + 1)) = 530721935910054725030078924 := by
  have hc : boundaryPieceBlock 66559 52992 128 413 104 = 530721935910054725030078924 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 53119. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 108518230063553046668272650425 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53120 through 53247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (53120 + i + 1) *
      refinedSplineSample (66559 - (53120 + i) + 1)) = 4108387619240863291198455318 := by
  have hc : boundaryPieceBlock 66559 53120 128 414 103 = 4108387619240863291198455318 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 53247. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 112626617682793909959471105743 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53248 through 53375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (53248 + i + 1) *
      refinedSplineSample (66559 - (53248 + i) + 1)) = 7315948838131126690684420210 := by
  have hc : boundaryPieceBlock 66559 53248 128 415 102 = 7315948838131126690684420210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 53375. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 119942566520925036650155525953 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 51328 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_400 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66559 - (51328 + i) + 1)) = 119942566520925036650155525953 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
