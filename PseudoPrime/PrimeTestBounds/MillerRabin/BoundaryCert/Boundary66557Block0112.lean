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

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7296 through 7421.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 276442635890447261336024487 := by
  have hc : boundaryPieceBlock 66557 7296 126 56 461 = 276442635890447261336024487 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7422 through 7423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (7422 + i + 1) *
      refinedSplineSample (66557 - (7422 + i) + 1)) = 4977353586698995696619539 := by
  have hc : boundaryPieceBlock 66557 7422 2 56 460 = 4977353586698995696619539 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7423. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 281419989477146257032644026 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7424 through 7549.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (7424 + i + 1) *
      refinedSplineSample (66557 - (7424 + i) + 1)) = 356182485669404738684883805 := by
  have hc : boundaryPieceBlock 66557 7424 126 57 460 = 356182485669404738684883805 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7549. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 637602475146550995717527831 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7550 through 7551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (7550 + i + 1) *
      refinedSplineSample (66557 - (7550 + i) + 1)) = 6361230479531471802292001 := by
  have hc : boundaryPieceBlock 66557 7550 2 57 459 = 6361230479531471802292001 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7551. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 643963705626082467519819832 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7552 through 7677.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (7552 + i + 1) *
      refinedSplineSample (66557 - (7552 + i) + 1)) = 450763006627805071826164122 := by
  have hc : boundaryPieceBlock 66557 7552 126 58 459 = 450763006627805071826164122 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7677. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 1094726712253887539345983954 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7678 through 7679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (7678 + i + 1) *
      refinedSplineSample (66557 - (7678 + i) + 1)) = 7906386359185453643990024 := by
  have hc : boundaryPieceBlock 66557 7678 2 58 458 = 7906386359185453643990024 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7679. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 1102633098613072992989973978 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7680 through 7805.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (7680 + i + 1) *
      refinedSplineSample (66557 - (7680 + i) + 1)) = 526666507526449897790420793 := by
  have hc : boundaryPieceBlock 66557 7680 126 59 458 = 526666507526449897790420793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7805. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 1629299606139522890780394771 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7806 through 7807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (7806 + i + 1) *
      refinedSplineSample (66557 - (7806 + i) + 1)) = 8763411995327367944648838 := by
  have hc : boundaryPieceBlock 66557 7806 2 59 457 = 8763411995327367944648838 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7807. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 1638063018134850258725043609 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7808 through 7933.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (7808 + i + 1) *
      refinedSplineSample (66557 - (7808 + i) + 1)) = 588311826810174374833618333 := by
  have hc : boundaryPieceBlock 66557 7808 126 60 457 = 588311826810174374833618333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7933. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 2226374844945024633558661942 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7934 through 7935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (7934 + i + 1) *
      refinedSplineSample (66557 - (7934 + i) + 1)) = 9769461669406545444262242 := by
  have hc : boundaryPieceBlock 66557 7934 2 60 456 = 9769461669406545444262242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7935. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 2236144306614431179002924184 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7936 through 8061.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (7936 + i + 1) *
      refinedSplineSample (66557 - (7936 + i) + 1)) = 591009522220568394879601737 := by
  have hc : boundaryPieceBlock 66557 7936 126 61 456 = 591009522220568394879601737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8061. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 2827153828834999573882525921 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8062 through 8063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (8062 + i + 1) *
      refinedSplineSample (66557 - (8062 + i) + 1)) = 8839864753052060532938724 := by
  have hc : boundaryPieceBlock 66557 8062 2 61 455 = 8839864753052060532938724 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8063. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 2835993693588051634415464645 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8064 through 8189.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (8064 + i + 1) *
      refinedSplineSample (66557 - (8064 + i) + 1)) = 540939144708710055040207240 := by
  have hc : boundaryPieceBlock 66557 8064 126 62 455 = 540939144708710055040207240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8189. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3376932838296761689455671885 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8190 through 8191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (8190 + i + 1) *
      refinedSplineSample (66557 - (8190 + i) + 1)) = 8159322451402745522393860 := by
  have hc : boundaryPieceBlock 66557 8190 2 62 454 = 8159322451402745522393860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8191. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3385092160748164434978065745 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8192 through 8317.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (8192 + i + 1) *
      refinedSplineSample (66557 - (8192 + i) + 1)) = 426897978414179802783019205 := by
  have hc : boundaryPieceBlock 66557 8192 126 63 454 = 426897978414179802783019205 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8317. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3811990139162344237761084950 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8318 through 8319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (8318 + i + 1) *
      refinedSplineSample (66557 - (8318 + i) + 1)) = 5045473250086412795142423 := by
  have hc : boundaryPieceBlock 66557 8318 2 63 453 = 5045473250086412795142423 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8319. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3817035612412430650556227373 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66557 - (7296 + i) + 1)) = 3817035612412430650556227373 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
