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
/-- Verify the signed convolution on indices 12416 through 12541.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 12874892402230806555133424265 := by
  have hc : boundaryPieceBlock 66557 12416 126 96 421 = 12874892402230806555133424265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12542 through 12543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (12542 + i + 1) *
      refinedSplineSample (66557 - (12542 + i) + 1)) = 210593658432626897277527737 := by
  have hc : boundaryPieceBlock 66557 12542 2 96 420 = 210593658432626897277527737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12543. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 13085486060663433452410952002 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12544 through 12669.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (12544 + i + 1) *
      refinedSplineSample (66557 - (12544 + i) + 1)) = 13493243203333087725823053234 := by
  have hc : boundaryPieceBlock 66557 12544 126 97 420 = 13493243203333087725823053234 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12669. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 26578729263996521178234005236 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12670 through 12671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (12670 + i + 1) *
      refinedSplineSample (66557 - (12670 + i) + 1)) = 216296088934234032173362585 := by
  have hc : boundaryPieceBlock 66557 12670 2 97 419 = 216296088934234032173362585 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12671. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 26795025352930755210407367821 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12672 through 12797.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (12672 + i + 1) *
      refinedSplineSample (66557 - (12672 + i) + 1)) = 13562925203402726929148597936 := by
  have hc : boundaryPieceBlock 66557 12672 126 98 419 = 13562925203402726929148597936 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12797. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 40357950556333482139555965757 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12798 through 12799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (12798 + i + 1) *
      refinedSplineSample (66557 - (12798 + i) + 1)) = 212602784989150997638964374 := by
  have hc : boundaryPieceBlock 66557 12798 2 98 418 = 212602784989150997638964374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12799. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 40570553341322633137194930131 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12800 through 12925.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (12800 + i + 1) *
      refinedSplineSample (66557 - (12800 + i) + 1)) = 13009249778282531792023584012 := by
  have hc : boundaryPieceBlock 66557 12800 126 99 418 = 13009249778282531792023584012 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12925. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 53579803119605164929218514143 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12926 through 12927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (12926 + i + 1) *
      refinedSplineSample (66557 - (12926 + i) + 1)) = 198573010944381058492052841 := by
  have hc : boundaryPieceBlock 66557 12926 2 99 417 = 198573010944381058492052841 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12927. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 53778376130549545987710566984 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12928 through 13053.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (12928 + i + 1) *
      refinedSplineSample (66557 - (12928 + i) + 1)) = 11777184565729179831436234038 := by
  have hc : boundaryPieceBlock 66557 12928 126 100 417 = 11777184565729179831436234038 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13053. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 65555560696278725819146801022 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13054 through 13055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (13054 + i + 1) *
      refinedSplineSample (66557 - (13054 + i) + 1)) = 173414195970702570007060028 := by
  have hc : boundaryPieceBlock 66557 13054 2 100 416 = 173414195970702570007060028 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13055. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 65728974892249428389153861050 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13056 through 13181.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (13056 + i + 1) *
      refinedSplineSample (66557 - (13056 + i) + 1)) = 9835498975519099203913033752 := by
  have hc : boundaryPieceBlock 66557 13056 126 101 416 = 9835498975519099203913033752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13181. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 75564473867768527593066894802 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13182 through 13183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (13182 + i + 1) *
      refinedSplineSample (66557 - (13182 + i) + 1)) = 137043795800770562482243049 := by
  have hc : boundaryPieceBlock 66557 13182 2 101 415 = 137043795800770562482243049 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13183. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 75701517663569298155549137851 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13184 through 13309.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (13184 + i + 1) *
      refinedSplineSample (66557 - (13184 + i) + 1)) = 7225770696620362998441139850 := by
  have hc : boundaryPieceBlock 66557 13184 126 102 415 = 7225770696620362998441139850 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13309. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 82927288360189661153990277701 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13310 through 13311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (13310 + i + 1) *
      refinedSplineSample (66557 - (13310 + i) + 1)) = 90892360399191304218512935 := by
  have hc : boundaryPieceBlock 66557 13310 2 102 414 = 90892360399191304218512935 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13311. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 83018180720588852458208790636 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13312 through 13437.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (13312 + i + 1) *
      refinedSplineSample (66557 - (13312 + i) + 1)) = 4071401929889427164876582744 := by
  have hc : boundaryPieceBlock 66557 13312 126 103 414 = 4071401929889427164876582744 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13437. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 87089582650478279623085373380 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13438 through 13439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (13438 + i + 1) *
      refinedSplineSample (66557 - (13438 + i) + 1)) = 37386826659574208838672116 := by
  have hc : boundaryPieceBlock 66557 13438 2 103 413 = 37386826659574208838672116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13439. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 87126969477137853831924045496 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66557 - (12416 + i) + 1)) = 87126969477137853831924045496 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
