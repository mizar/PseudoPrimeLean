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
/-- Verify the signed convolution on indices 47232 through 47357.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -1235533892034737145229225678275 := by
  have hc : boundaryPieceBlock 66557 47232 126 368 149 = -1235533892034737145229225678275 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47358 through 47359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (47358 + i + 1) *
      refinedSplineSample (66557 - (47358 + i) + 1)) = -19320674069139776307525574132 := by
  have hc : boundaryPieceBlock 66557 47358 2 368 148 = -19320674069139776307525574132 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47359. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -1254854566103876921536751252407 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47360 through 47485.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (47360 + i + 1) *
      refinedSplineSample (66557 - (47360 + i) + 1)) = -1193214737960220129860344979226 := by
  have hc : boundaryPieceBlock 66557 47360 126 369 148 = -1193214737960220129860344979226 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47485. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -2448069304064097051397096231633 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47486 through 47487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (47486 + i + 1) *
      refinedSplineSample (66557 - (47486 + i) + 1)) = -18516789515039435107305107344 := by
  have hc : boundaryPieceBlock 66557 47486 2 369 147 = -18516789515039435107305107344 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47487. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -2466586093579136486504401338977 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47488 through 47613.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (47488 + i + 1) *
      refinedSplineSample (66557 - (47488 + i) + 1)) = -1135116197468813769684454308081 := by
  have hc : boundaryPieceBlock 66557 47488 126 370 147 = -1135116197468813769684454308081 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47613. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -3601702291047950256188855647058 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47614 through 47615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (47614 + i + 1) *
      refinedSplineSample (66557 - (47614 + i) + 1)) = -17483310074953134037310388830 := by
  have hc : boundaryPieceBlock 66557 47614 2 370 146 = -17483310074953134037310388830 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47615. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -3619185601122903390226166035888 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47616 through 47741.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (47616 + i + 1) *
      refinedSplineSample (66557 - (47616 + i) + 1)) = -1063858349069199337769436693385 := by
  have hc : boundaryPieceBlock 66557 47616 126 371 146 = -1063858349069199337769436693385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47741. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -4683043950192102727995602729273 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47742 through 47743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (47742 + i + 1) *
      refinedSplineSample (66557 - (47742 + i) + 1)) = -16261548008536541665499097301 := by
  have hc : boundaryPieceBlock 66557 47742 2 371 145 = -16261548008536541665499097301 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47743. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -4699305498200639269661101826574 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47744 through 47869.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (47744 + i + 1) *
      refinedSplineSample (66557 - (47744 + i) + 1)) = -982016018251546310913205362853 := by
  have hc : boundaryPieceBlock 66557 47744 126 372 145 = -982016018251546310913205362853 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47869. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -5681321516452185580574307189427 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47870 through 47871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (47870 + i + 1) *
      refinedSplineSample (66557 - (47870 + i) + 1)) = -14891864967098228868918819443 := by
  have hc : boundaryPieceBlock 66557 47870 2 372 144 = -14891864967098228868918819443 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47871. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -5696213381419283809443226008870 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47872 through 47997.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (47872 + i + 1) *
      refinedSplineSample (66557 - (47872 + i) + 1)) = -892094927338782519677253830545 := by
  have hc : boundaryPieceBlock 66557 47872 126 373 144 = -892094927338782519677253830545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47997. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -6588308308758066329120479839415 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47998 through 47999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (47998 + i + 1) *
      refinedSplineSample (66557 - (47998 + i) + 1)) = -13413341138859820120287143340 := by
  have hc : boundaryPieceBlock 66557 47998 2 373 143 = -13413341138859820120287143340 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47999. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -6601721649896926149240766982755 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48000 through 48125.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (48000 + i + 1) *
      refinedSplineSample (66557 - (48000 + i) + 1)) = -796493431524161356728963397523 := by
  have hc : boundaryPieceBlock 66557 48000 126 374 143 = -796493431524161356728963397523 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48125. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -7398215081421087505969730380278 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48126 through 48127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (48126 + i + 1) *
      refinedSplineSample (66557 - (48126 + i) + 1)) = -11862881838038840138351615296 := by
  have hc : boundaryPieceBlock 66557 48126 2 374 142 = -11862881838038840138351615296 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48127. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -7410077963259126346108081995574 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48128 through 48253.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (48128 + i + 1) *
      refinedSplineSample (66557 - (48128 + i) + 1)) = -697439887763347326342040118965 := by
  have hc : boundaryPieceBlock 66557 48128 126 375 142 = -697439887763347326342040118965 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48253. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -8107517851022473672450122114539 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48254 through 48255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (48254 + i + 1) *
      refinedSplineSample (66557 - (48254 + i) + 1)) = -10274346548763185901497281770 := by
  have hc : boundaryPieceBlock 66557 48254 2 375 141 = -10274346548763185901497281770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48255. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -8117792197571236858351619396309 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66557 - (47232 + i) + 1)) = -8117792197571236858351619396309 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
