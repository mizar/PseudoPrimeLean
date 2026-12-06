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
/-- Verify the signed convolution on indices 14464 through 14589.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = -1877237537187524707857037816 := by
  have hc : boundaryPieceBlock 66557 14464 126 112 405 = -1877237537187524707857037816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14590 through 14591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (14590 + i + 1) *
      refinedSplineSample (66557 - (14590 + i) + 1)) = 28949114163833708976116915 := by
  have hc : boundaryPieceBlock 66557 14590 2 112 404 = 28949114163833708976116915 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14591. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = -1848288423023690998880920901 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14592 through 14717.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (14592 + i + 1) *
      refinedSplineSample (66557 - (14592 + i) + 1)) = 6415520283991852128468673962 := by
  have hc : boundaryPieceBlock 66557 14592 126 113 404 = 6415520283991852128468673962 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14717. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 4567231860968161129587753061 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14718 through 14719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (14718 + i + 1) *
      refinedSplineSample (66557 - (14718 + i) + 1)) = 181992275300653329417814054 := by
  have hc : boundaryPieceBlock 66557 14718 2 113 403 = 181992275300653329417814054 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14719. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 4749224136268814459005567115 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14720 through 14845.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (14720 + i + 1) *
      refinedSplineSample (66557 - (14720 + i) + 1)) = 17424578194539533248147874613 := by
  have hc : boundaryPieceBlock 66557 14720 126 114 403 = 17424578194539533248147874613 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14845. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 22173802330808347707153441728 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14846 through 14847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (14846 + i + 1) *
      refinedSplineSample (66557 - (14846 + i) + 1)) = 378418879008528378834776293 := by
  have hc : boundaryPieceBlock 66557 14846 2 114 402 = 378418879008528378834776293 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14847. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 22552221209816876085988218021 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14848 through 14973.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (14848 + i + 1) *
      refinedSplineSample (66557 - (14848 + i) + 1)) = 31141458232902004992031231410 := by
  have hc : boundaryPieceBlock 66557 14848 126 115 402 = 31141458232902004992031231410 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14973. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 53693679442718881078019449431 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14974 through 14975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (14974 + i + 1) *
      refinedSplineSample (66557 - (14974 + i) + 1)) = 617077328577037113644646966 := by
  have hc : boundaryPieceBlock 66557 14974 2 115 401 = 617077328577037113644646966 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14975. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 54310756771295918191664096397 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14976 through 15101.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (14976 + i + 1) *
      refinedSplineSample (66557 - (14976 + i) + 1)) = 47427947095056908563826248674 := by
  have hc : boundaryPieceBlock 66557 14976 126 116 401 = 47427947095056908563826248674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15101. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 101738703866352826755490345071 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15102 through 15103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (15102 + i + 1) *
      refinedSplineSample (66557 - (15102 + i) + 1)) = 894710713339856613426925839 := by
  have hc : boundaryPieceBlock 66557 15102 2 116 400 = 894710713339856613426925839 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15103. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 102633414579692683368917270910 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15104 through 15229.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (15104 + i + 1) *
      refinedSplineSample (66557 - (15104 + i) + 1)) = 66008670972267146535412610258 := by
  have hc : boundaryPieceBlock 66557 15104 126 117 400 = 66008670972267146535412610258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15229. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 168642085551959829904329881168 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15230 through 15231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (15230 + i + 1) *
      refinedSplineSample (66557 - (15230 + i) + 1)) = 1205816061197326358088989809 := by
  have hc : boundaryPieceBlock 66557 15230 2 117 399 = 1205816061197326358088989809 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15231. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 169847901613157156262418870977 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15232 through 15357.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (15232 + i + 1) *
      refinedSplineSample (66557 - (15232 + i) + 1)) = 86463566941981021147218266387 := by
  have hc : boundaryPieceBlock 66557 15232 126 118 399 = 86463566941981021147218266387 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15357. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 256311468555138177409637137364 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15358 through 15359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (15358 + i + 1) *
      refinedSplineSample (66557 - (15358 + i) + 1)) = 1542576562473987604982498339 := by
  have hc : boundaryPieceBlock 66557 15358 2 118 398 = 1542576562473987604982498339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15359. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 257854045117612165014619635703 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15360 through 15485.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (15360 + i + 1) *
      refinedSplineSample (66557 - (15360 + i) + 1)) = 108234843320712720981657855899 := by
  have hc : boundaryPieceBlock 66557 15360 126 119 398 = 108234843320712720981657855899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15485. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 366088888438324885996277491602 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15486 through 15487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (15486 + i + 1) *
      refinedSplineSample (66557 - (15486 + i) + 1)) = 1895122331521066214611231897 := by
  have hc : boundaryPieceBlock 66557 15486 2 119 397 = 1895122331521066214611231897 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15487. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 367984010769845952210888723499 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66557 - (14464 + i) + 1)) = 367984010769845952210888723499 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
