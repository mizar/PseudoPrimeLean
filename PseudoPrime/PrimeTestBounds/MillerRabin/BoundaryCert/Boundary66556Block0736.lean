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
/-- Verify the signed convolution on indices 47232 through 47356.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -1225671404356943910548460815253 := by
  have hc : boundaryPieceBlock 66556 47232 125 368 149 = -1225671404356943910548460815253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47357 through 47359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (47357 + i + 1) *
      refinedSplineSample (66556 - (47357 + i) + 1)) = -28978508148403264423933599884 := by
  have hc : boundaryPieceBlock 66556 47357 3 368 148 = -28978508148403264423933599884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47359. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -1254649912505347174972394415137 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47360 through 47484.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (47360 + i + 1) *
      refinedSplineSample (66556 - (47360 + i) + 1)) = -1183618048141110192598118666926 := by
  have hc : boundaryPieceBlock 66556 47360 125 369 148 = -1183618048141110192598118666926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47484. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -2438267960646457367570513082063 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47485 through 47487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (47485 + i + 1) *
      refinedSplineSample (66556 - (47485 + i) + 1)) = -27771153137682013564215304891 := by
  have hc : boundaryPieceBlock 66556 47485 3 369 147 = -27771153137682013564215304891 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47487. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -2466039113784139381134728386954 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47488 through 47612.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (47488 + i + 1) *
      refinedSplineSample (66556 - (47488 + i) + 1)) = -1125919941805965535977442560424 := by
  have hc : boundaryPieceBlock 66556 47488 125 370 147 = -1125919941805965535977442560424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47612. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -3591959055590104917112170947378 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47613 through 47615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (47613 + i + 1) *
      refinedSplineSample (66556 - (47613 + i) + 1)) = -26219631943795089078975198339 := by
  have hc : boundaryPieceBlock 66556 47613 3 370 146 = -26219631943795089078975198339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47615. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -3618178687533900006191146145717 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47616 through 47740.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (47616 + i + 1) *
      refinedSplineSample (66556 - (47616 + i) + 1)) = -1055176410401395946249414166184 := by
  have hc : boundaryPieceBlock 66556 47616 125 371 146 = -1055176410401395946249414166184 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47740. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -4673355097935295952440560311901 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47741 through 47743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (47741 + i + 1) *
      refinedSplineSample (66556 - (47741 + i) + 1)) = -24385911957292299835185805476 := by
  have hc : boundaryPieceBlock 66556 47741 3 371 145 = -24385911957292299835185805476 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47743. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -4697741009892588252275746117377 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47744 through 47868.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (47744 + i + 1) *
      refinedSplineSample (66556 - (47744 + i) + 1)) = -973941765851389474494600139156 := by
  have hc : boundaryPieceBlock 66556 47744 125 372 145 = -973941765851389474494600139156 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47868. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -5671682775743977726770346256533 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47869 through 47871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (47869 + i + 1) *
      refinedSplineSample (66556 - (47869 + i) + 1)) = -22330532944031418130174008406 := by
  have hc : boundaryPieceBlock 66556 47869 3 372 144 = -22330532944031418130174008406 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47871. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -5694013308688009144900520264939 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47872 through 47996.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (47872 + i + 1) *
      refinedSplineSample (66556 - (47872 + i) + 1)) = -884701689865671059940698217189 := by
  have hc : boundaryPieceBlock 66556 47872 125 373 144 = -884701689865671059940698217189 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47996. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -6578714998553680204841218482128 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47997 through 47999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (47997 + i + 1) *
      refinedSplineSample (66556 - (47997 + i) + 1)) = -20112108188467330615998166590 := by
  have hc : boundaryPieceBlock 66556 47997 3 373 143 = -20112108188467330615998166590 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47999. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -6598827106742147535457216648718 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48000 through 48124.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (48000 + i + 1) *
      refinedSplineSample (66556 - (48000 + i) + 1)) = -789835135281340285369284103918 := by
  have hc : boundaryPieceBlock 66556 48000 125 374 143 = -789835135281340285369284103918 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48124. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -7388662242023487820826500752636 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48125 through 48127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (48125 + i + 1) *
      refinedSplineSample (66556 - (48125 + i) + 1)) = -17785981340635887493781250144 := by
  have hc : boundaryPieceBlock 66556 48125 3 374 142 = -17785981340635887493781250144 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48127. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -7406448223364123708320282002780 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48128 through 48252.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (48128 + i + 1) *
      refinedSplineSample (66556 - (48128 + i) + 1)) = -691552140972385169483495824634 := by
  have hc : boundaryPieceBlock 66556 48128 125 375 142 = -691552140972385169483495824634 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48252. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -8098000364336508877803777827414 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48253 through 48255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (48253 + i + 1) *
      refinedSplineSample (66556 - (48253 + i) + 1)) = -15402930900405767898461163825 := by
  have hc : boundaryPieceBlock 66556 48253 3 375 141 = -15402930900405767898461163825 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48255. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -8113403295236914645702238991239 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66556 - (47232 + i) + 1)) = -8113403295236914645702238991239 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
