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
/-- Verify the signed convolution on indices 4224 through 4351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = -96642031685824787335502929 := by
  have hc : boundaryPieceBlock 66559 4224 128 32 485 = -96642031685824787335502929 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4352 through 4479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (4352 + i + 1) *
      refinedSplineSample (66559 - (4352 + i) + 1)) = -68214678866108929870522058 := by
  have hc : boundaryPieceBlock 66559 4352 128 33 484 = -68214678866108929870522058 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4479. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = -164856710551933717206024987 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4480 through 4607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (4480 + i + 1) *
      refinedSplineSample (66559 - (4480 + i) + 1)) = -23862531723508532776282414 := by
  have hc : boundaryPieceBlock 66559 4480 128 34 483 = -23862531723508532776282414 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4607. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = -188719242275442249982307401 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4608 through 4735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (4608 + i + 1) *
      refinedSplineSample (66559 - (4608 + i) + 1)) = 29233630964524988382339899 := by
  have hc : boundaryPieceBlock 66559 4608 128 35 482 = 29233630964524988382339899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4735. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = -159485611310917261599967502 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4736 through 4863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (4736 + i + 1) *
      refinedSplineSample (66559 - (4736 + i) + 1)) = 82907547763850940321641925 := by
  have hc : boundaryPieceBlock 66559 4736 128 36 481 = 82907547763850940321641925 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4863. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = -76578063547066321278325577 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4864 through 4991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (4864 + i + 1) *
      refinedSplineSample (66559 - (4864 + i) + 1)) = 129837939181968200723850753 := by
  have hc : boundaryPieceBlock 66559 4864 128 37 480 = 129837939181968200723850753 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4991. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 53259875634901879445525176 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4992 through 5119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (4992 + i + 1) *
      refinedSplineSample (66559 - (4992 + i) + 1)) = 166317322579216630844222626 := by
  have hc : boundaryPieceBlock 66559 4992 128 38 479 = 166317322579216630844222626 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5119. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 219577198214118510289747802 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5120 through 5247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (5120 + i + 1) *
      refinedSplineSample (66559 - (5120 + i) + 1)) = 189213486054267669184160060 := by
  have hc : boundaryPieceBlock 66559 5120 128 39 478 = 189213486054267669184160060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5247. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 408790684268386179473907862 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5248 through 5375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66559 - (5248 + i) + 1)) = 194711339813498491180027180 := by
  have hc : boundaryPieceBlock 66559 5248 128 40 477 = 194711339813498491180027180 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5375. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 603502024081884670653935042 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5376 through 5503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (5376 + i + 1) *
      refinedSplineSample (66559 - (5376 + i) + 1)) = 179476786698467351498712551 := by
  have hc : boundaryPieceBlock 66559 5376 128 41 476 = 179476786698467351498712551 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5503. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 782978810780352022152647593 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5504 through 5631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (5504 + i + 1) *
      refinedSplineSample (66559 - (5504 + i) + 1)) = 143366640327984606638703316 := by
  have hc : boundaryPieceBlock 66559 5504 128 42 475 = 143366640327984606638703316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5631. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 926345451108336628791350909 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5632 through 5759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (5632 + i + 1) *
      refinedSplineSample (66559 - (5632 + i) + 1)) = 91943950654881956349994041 := by
  have hc : boundaryPieceBlock 66559 5632 128 43 474 = 91943950654881956349994041 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5759. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 1018289401763218585141344950 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5760 through 5887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (5760 + i + 1) *
      refinedSplineSample (66559 - (5760 + i) + 1)) = 31893887452402175012269424 := by
  have hc : boundaryPieceBlock 66559 5760 128 44 473 = 31893887452402175012269424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5887. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 1050183289215620760153614374 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5888 through 6015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (5888 + i + 1) *
      refinedSplineSample (66559 - (5888 + i) + 1)) = -28935247312216633829641154 := by
  have hc : boundaryPieceBlock 66559 5888 128 45 472 = -28935247312216633829641154 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 6015. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 1021248041903404126323973220 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6016 through 6143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (6016 + i + 1) *
      refinedSplineSample (66559 - (6016 + i) + 1)) = -82945190051484121357879760 := by
  have hc : boundaryPieceBlock 66559 6016 128 46 471 = -82945190051484121357879760 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 6143. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 938302851851920004966093460 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6144 through 6271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (6144 + i + 1) *
      refinedSplineSample (66559 - (6144 + i) + 1)) = -123637915236670565573385041 := by
  have hc : boundaryPieceBlock 66559 6144 128 47 470 = -123637915236670565573385041 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 6271. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 814664936615249439392708419 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 4224 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_32 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66559 - (4224 + i) + 1)) = 814664936615249439392708419 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
