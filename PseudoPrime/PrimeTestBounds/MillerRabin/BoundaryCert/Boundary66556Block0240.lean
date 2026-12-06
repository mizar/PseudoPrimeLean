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
/-- Verify the signed convolution on indices 15488 through 15612.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 129516699649594137207123621196 := by
  have hc : boundaryPieceBlock 66556 15488 125 120 397 = 129516699649594137207123621196 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15613 through 15615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (15613 + i + 1) *
      refinedSplineSample (66556 - (15613 + i) + 1)) = 3375341423023218881630004126 := by
  have hc : boundaryPieceBlock 66556 15613 3 120 396 = 3375341423023218881630004126 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15615. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 132892041072617356088753625322 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15616 through 15740.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (15616 + i + 1) *
      refinedSplineSample (66556 - (15616 + i) + 1)) = 151564582946420756177251620804 := by
  have hc : boundaryPieceBlock 66556 15616 125 121 396 = 151564582946420756177251620804 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15740. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 284456624019038112266005246126 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15741 through 15743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (15741 + i + 1) *
      refinedSplineSample (66556 - (15741 + i) + 1)) = 3895367057680316036846458281 := by
  have hc : boundaryPieceBlock 66556 15741 3 121 395 = 3895367057680316036846458281 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15743. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 288351991076718428302851704407 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15744 through 15868.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (15744 + i + 1) *
      refinedSplineSample (66556 - (15744 + i) + 1)) = 172540960294231377777626999905 := by
  have hc : boundaryPieceBlock 66556 15744 125 122 395 = 172540960294231377777626999905 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15868. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 460892951370949806080478704312 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15869 through 15871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (15869 + i + 1) *
      refinedSplineSample (66556 - (15869 + i) + 1)) = 4378241561973641811074926668 := by
  have hc : boundaryPieceBlock 66556 15869 3 122 394 = 4378241561973641811074926668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15871. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 465271192932923447891553630980 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15872 through 15996.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (15872 + i + 1) *
      refinedSplineSample (66556 - (15872 + i) + 1)) = 191474831186069942792287770491 := by
  have hc : boundaryPieceBlock 66556 15872 125 123 394 = 191474831186069942792287770491 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15996. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 656746024118993390683841401471 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15997 through 15999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (15997 + i + 1) *
      refinedSplineSample (66556 - (15997 + i) + 1)) = 4800043119614816143657579986 := by
  have hc : boundaryPieceBlock 66556 15997 3 123 393 = 4800043119614816143657579986 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15999. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 661546067238608206827498981457 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16000 through 16124.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (16000 + i + 1) *
      refinedSplineSample (66556 - (16000 + i) + 1)) = 207349547755865689259157631349 := by
  have hc : boundaryPieceBlock 66556 16000 125 124 393 = 207349547755865689259157631349 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16124. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 868895614994473896086656612806 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16125 through 16127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (16125 + i + 1) *
      refinedSplineSample (66556 - (16125 + i) + 1)) = 5136041991920619815834796368 := by
  have hc : boundaryPieceBlock 66556 16125 3 124 392 = 5136041991920619815834796368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16127. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 874031656986394515902491409174 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16128 through 16252.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (16128 + i + 1) *
      refinedSplineSample (66556 - (16128 + i) + 1)) = 219140958775970075993382940837 := by
  have hc : boundaryPieceBlock 66556 16128 125 125 392 = 219140958775970075993382940837 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16252. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1093172615762364591895874350011 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16253 through 16255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (16253 + i + 1) *
      refinedSplineSample (66556 - (16253 + i) + 1)) = 5361926730210301167192491679 := by
  have hc : boundaryPieceBlock 66556 16253 3 125 391 = 5361926730210301167192491679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16255. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1098534542492574893063066841690 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16256 through 16380.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (16256 + i + 1) *
      refinedSplineSample (66556 - (16256 + i) + 1)) = 225844967531865646627601230550 := by
  have hc : boundaryPieceBlock 66556 16256 125 126 391 = 225844967531865646627601230550 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16380. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1324379510024440539690668072240 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16381 through 16383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (16381 + i + 1) *
      refinedSplineSample (66556 - (16381 + i) + 1)) = 5453889504922711209506941975 := by
  have hc : boundaryPieceBlock 66556 16381 3 126 390 = 5453889504922711209506941975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16383. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1329833399529363250900175014215 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16384 through 16508.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (16384 + i + 1) *
      refinedSplineSample (66556 - (16384 + i) + 1)) = 226494984625874127011236622377 := by
  have hc : boundaryPieceBlock 66556 16384 125 127 390 = 226494984625874127011236622377 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16508. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1556328384155237377911411636592 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16509 through 16511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (16509 + i + 1) *
      refinedSplineSample (66556 - (16509 + i) + 1)) = 5389518375106704450903528430 := by
  have hc : boundaryPieceBlock 66556 16509 3 127 389 = 5389518375106704450903528430 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16511. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1561717902530344082362315165022 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66556 - (15488 + i) + 1)) = 1561717902530344082362315165022 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
