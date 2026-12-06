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
/-- Verify the signed convolution on indices 51328 through 51453.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 66008670972267146535412610258 := by
  have hc : boundaryPieceBlock 66557 51328 126 400 117 = 66008670972267146535412610258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51454 through 51455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (51454 + i + 1) *
      refinedSplineSample (66557 - (51454 + i) + 1)) = 894710713339856613426925839 := by
  have hc : boundaryPieceBlock 66557 51454 2 400 116 = 894710713339856613426925839 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51455. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 66903381685607003148839536097 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51456 through 51581.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (51456 + i + 1) *
      refinedSplineSample (66557 - (51456 + i) + 1)) = 47427947095056908563826248674 := by
  have hc : boundaryPieceBlock 66557 51456 126 401 116 = 47427947095056908563826248674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51581. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 114331328780663911712665784771 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51582 through 51583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (51582 + i + 1) *
      refinedSplineSample (66557 - (51582 + i) + 1)) = 617077328577037113644646966 := by
  have hc : boundaryPieceBlock 66557 51582 2 401 115 = 617077328577037113644646966 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51583. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 114948406109240948826310431737 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51584 through 51709.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (51584 + i + 1) *
      refinedSplineSample (66557 - (51584 + i) + 1)) = 31141458232902004992031231410 := by
  have hc : boundaryPieceBlock 66557 51584 126 402 115 = 31141458232902004992031231410 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51709. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 146089864342142953818341663147 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51710 through 51711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (51710 + i + 1) *
      refinedSplineSample (66557 - (51710 + i) + 1)) = 378418879008528378834776293 := by
  have hc : boundaryPieceBlock 66557 51710 2 402 114 = 378418879008528378834776293 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51711. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 146468283221151482197176439440 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51712 through 51837.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (51712 + i + 1) *
      refinedSplineSample (66557 - (51712 + i) + 1)) = 17424578194539533248147874613 := by
  have hc : boundaryPieceBlock 66557 51712 126 403 114 = 17424578194539533248147874613 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51837. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 163892861415691015445324314053 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51838 through 51839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (51838 + i + 1) *
      refinedSplineSample (66557 - (51838 + i) + 1)) = 181992275300653329417814054 := by
  have hc : boundaryPieceBlock 66557 51838 2 403 113 = 181992275300653329417814054 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51839. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 164074853690991668774742128107 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51840 through 51965.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (51840 + i + 1) *
      refinedSplineSample (66557 - (51840 + i) + 1)) = 6415520283991852128468673962 := by
  have hc : boundaryPieceBlock 66557 51840 126 404 113 = 6415520283991852128468673962 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51965. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 170490373974983520903210802069 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51966 through 51967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (51966 + i + 1) *
      refinedSplineSample (66557 - (51966 + i) + 1)) = 28949114163833708976116915 := by
  have hc : boundaryPieceBlock 66557 51966 2 404 112 = 28949114163833708976116915 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51967. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 170519323089147354612186918984 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51968 through 52093.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (51968 + i + 1) *
      refinedSplineSample (66557 - (51968 + i) + 1)) = -1877237537187524707857037816 := by
  have hc : boundaryPieceBlock 66557 51968 126 405 112 = -1877237537187524707857037816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52093. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 168642085551959829904329881168 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52094 through 52095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (52094 + i + 1) *
      refinedSplineSample (66557 - (52094 + i) + 1)) = -81553112546487946644360659 := by
  have hc : boundaryPieceBlock 66557 52094 2 405 111 = -81553112546487946644360659 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52095. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 168560532439413341957685520509 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52096 through 52221.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (52096 + i + 1) *
      refinedSplineSample (66557 - (52096 + i) + 1)) = -7559929949771732647012355140 := by
  have hc : boundaryPieceBlock 66557 52096 126 406 111 = -7559929949771732647012355140 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52221. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 161000602489641609310673165369 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52222 through 52223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (52222 + i + 1) *
      refinedSplineSample (66557 - (52222 + i) + 1)) = -152001786024078343031403299 := by
  have hc : boundaryPieceBlock 66557 52222 2 406 110 = -152001786024078343031403299 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52223. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 160848600703617530967641762070 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52224 through 52349.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (52224 + i + 1) *
      refinedSplineSample (66557 - (52224 + i) + 1)) = -10837031410147275116918159401 := by
  have hc : boundaryPieceBlock 66557 52224 126 407 110 = -10837031410147275116918159401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52349. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 150011569293470255850723602669 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52350 through 52351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (52350 + i + 1) *
      refinedSplineSample (66557 - (52350 + i) + 1)) = -186366954504198508002516667 := by
  have hc : boundaryPieceBlock 66557 52350 2 407 109 = -186366954504198508002516667 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52351. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 149825202338966057342721086002 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66557 - (51328 + i) + 1)) = 149825202338966057342721086002 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
