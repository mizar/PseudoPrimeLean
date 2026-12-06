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
/-- Verify the signed convolution on indices 53376 through 53500.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 9767210856352219064386219599 := by
  have hc : boundaryPieceBlock 66556 53376 125 416 101 = 9767210856352219064386219599 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53501 through 53503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (53501 + i + 1) *
      refinedSplineSample (66556 - (53501 + i) + 1)) = 260313836125796814309843908 := by
  have hc : boundaryPieceBlock 66556 53501 3 416 100 = 260313836125796814309843908 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53503. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 10027524692478015878696063507 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53504 through 53628.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (53504 + i + 1) *
      refinedSplineSample (66556 - (53504 + i) + 1)) = 11690868124745520907250447984 := by
  have hc : boundaryPieceBlock 66556 53504 125 417 100 = 11690868124745520907250447984 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53628. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 21718392817223536785946511491 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53629 through 53631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (53629 + i + 1) *
      refinedSplineSample (66556 - (53629 + i) + 1)) = 297987743004943502491425658 := by
  have hc : boundaryPieceBlock 66556 53629 3 417 99 = 297987743004943502491425658 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53631. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 22016380560228480288437937149 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53632 through 53756.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (53632 + i + 1) *
      refinedSplineSample (66556 - (53632 + i) + 1)) = 12910479558418808137003332110 := by
  have hc : boundaryPieceBlock 66556 53632 125 418 99 = 12910479558418808137003332110 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53756. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 34926860118647288425441269259 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53757 through 53759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (53757 + i + 1) *
      refinedSplineSample (66556 - (53757 + i) + 1)) = 318970424281566162476155258 := by
  have hc : boundaryPieceBlock 66556 53757 3 418 98 = 318970424281566162476155258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53759. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 35245830542928854587917424517 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53760 through 53884.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (53760 + i + 1) *
      refinedSplineSample (66556 - (53760 + i) + 1)) = 13457229755618112735156933355 := by
  have hc : boundaryPieceBlock 66556 53760 125 419 98 = 13457229755618112735156933355 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53884. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 48703060298546967323074357872 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53885 through 53887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (53885 + i + 1) *
      refinedSplineSample (66556 - (53885 + i) + 1)) = 324452360228362045390606797 := by
  have hc : boundaryPieceBlock 66556 53885 3 419 97 = 324452360228362045390606797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53887. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 49027512658775329368464964669 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53888 through 54012.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (53888 + i + 1) *
      refinedSplineSample (66556 - (53888 + i) + 1)) = 13385755898621300424350608168 := by
  have hc : boundaryPieceBlock 66556 53888 125 420 97 = 13385755898621300424350608168 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54012. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 62413268557396629792815572837 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54013 through 54015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (54013 + i + 1) *
      refinedSplineSample (66556 - (54013 + i) + 1)) = 315847137193593743664197412 := by
  have hc : boundaryPieceBlock 66556 54013 3 420 96 = 315847137193593743664197412 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54015. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 62729115694590223536479770249 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54016 through 54140.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (54016 + i + 1) *
      refinedSplineSample (66556 - (54016 + i) + 1)) = 12770277451535775487813918770 := by
  have hc : boundaryPieceBlock 66556 54016 125 421 96 = 12770277451535775487813918770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54140. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 75499393146125999024293689019 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54141 through 54143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (54141 + i + 1) *
      refinedSplineSample (66556 - (54141 + i) + 1)) = 295333545096028171736465349 := by
  have hc : boundaryPieceBlock 66556 54141 3 421 95 = 295333545096028171736465349 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54143. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 75794726691222027196030154368 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54144 through 54268.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (54144 + i + 1) *
      refinedSplineSample (66556 - (54144 + i) + 1)) = 11715090053277293906518776443 := by
  have hc : boundaryPieceBlock 66556 54144 125 422 95 = 11715090053277293906518776443 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54268. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 87509816744499321102548930811 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54269 through 54271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (54269 + i + 1) *
      refinedSplineSample (66556 - (54269 + i) + 1)) = 265690138872275988710626859 := by
  have hc : boundaryPieceBlock 66556 54269 3 422 94 = 265690138872275988710626859 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54271. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 87775506883371597091259557670 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54272 through 54396.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (54272 + i + 1) *
      refinedSplineSample (66556 - (54272 + i) + 1)) = 10341271559133711952034446374 := by
  have hc : boundaryPieceBlock 66556 54272 125 423 94 = 10341271559133711952034446374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54396. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 98116778442505309043294004044 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54397 through 54399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (54397 + i + 1) *
      refinedSplineSample (66556 - (54397 + i) + 1)) = 229901645377041459651804630 := by
  have hc : boundaryPieceBlock 66556 54397 3 423 93 = 229901645377041459651804630 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54399. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 98346680087882350502945808674 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66556 - (53376 + i) + 1)) = 98346680087882350502945808674 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
