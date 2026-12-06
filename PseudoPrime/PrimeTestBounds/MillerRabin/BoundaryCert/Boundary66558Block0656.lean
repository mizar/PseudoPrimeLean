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

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42112 through 42238.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 28835104310337143387560639710357 := by
  have hc : boundaryPieceBlock 66558 42112 127 328 189 = 28835104310337143387560639710357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42239 through 42239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (42239 + i + 1) *
      refinedSplineSample (66558 - (42239 + i) + 1)) = 221178410552678026987833496470 := by
  have hc : boundaryPieceBlock 66558 42239 1 328 188 = 221178410552678026987833496470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42239. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 29056282720889821414548473206827 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42240 through 42366.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (42240 + i + 1) *
      refinedSplineSample (66558 - (42240 + i) + 1)) = 27348490025330823181387062202709 := by
  have hc : boundaryPieceBlock 66558 42240 127 329 188 = 27348490025330823181387062202709 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42366. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 56404772746220644595935535409536 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42367 through 42367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (42367 + i + 1) *
      refinedSplineSample (66558 - (42367 + i) + 1)) = 209525537470079517619526519280 := by
  have hc : boundaryPieceBlock 66558 42367 1 329 187 = 209525537470079517619526519280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42367. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 56614298283690724113555061928816 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42368 through 42494.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (42368 + i + 1) *
      refinedSplineSample (66558 - (42368 + i) + 1)) = 25876280589317304976034491316919 := by
  have hc : boundaryPieceBlock 66558 42368 127 330 187 = 25876280589317304976034491316919 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42494. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 82490578873008029089589553245735 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42495 through 42495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (42495 + i + 1) *
      refinedSplineSample (66558 - (42495 + i) + 1)) = 197998006013994995515261447520 := by
  have hc : boundaryPieceBlock 66558 42495 1 330 186 = 197998006013994995515261447520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42495. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 82688576879022024085104814693255 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42496 through 42622.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (42496 + i + 1) *
      refinedSplineSample (66558 - (42496 + i) + 1)) = 24421498603404938537155352666846 := by
  have hc : boundaryPieceBlock 66558 42496 127 331 186 = 24421498603404938537155352666846 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42622. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 107110075482426962622260167360101 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42623 through 42623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (42623 + i + 1) *
      refinedSplineSample (66558 - (42623 + i) + 1)) = 186619573563505583044519380710 := by
  have hc : boundaryPieceBlock 66558 42623 1 331 185 = 186619573563505583044519380710 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42623. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 107296695055990468205304686740811 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42624 through 42750.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (42624 + i + 1) *
      refinedSplineSample (66558 - (42624 + i) + 1)) = 22987159794535629784112944654785 := by
  have hc : boundaryPieceBlock 66558 42624 127 332 185 = 22987159794535629784112944654785 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42750. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 130283854850526097989417631395596 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42751 through 42751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (42751 + i + 1) *
      refinedSplineSample (66558 - (42751 + i) + 1)) = 175413958989129577291257718978 := by
  have hc : boundaryPieceBlock 66558 42751 1 332 184 = 175413958989129577291257718978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42751. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 130459268809515227566708889114574 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42752 through 42878.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (42752 + i + 1) *
      refinedSplineSample (66558 - (42752 + i) + 1)) = 21576264452975645502899081436873 := by
  have hc : boundaryPieceBlock 66558 42752 127 333 184 = 21576264452975645502899081436873 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42878. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 152035533262490873069607970551447 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42879 through 42879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (42879 + i + 1) *
      refinedSplineSample (66558 - (42879 + i) + 1)) = 164404646543683203835173377598 := by
  have hc : boundaryPieceBlock 66558 42879 1 333 183 = 164404646543683203835173377598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 42879. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 152199937909034556273443143929045 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42880 through 43006.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (42880 + i + 1) *
      refinedSplineSample (66558 - (42880 + i) + 1)) = 20191761197831353908305009134008 := by
  have hc : boundaryPieceBlock 66558 42880 127 334 183 = 20191761197831353908305009134008 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43006. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 172391699106865910181748153063053 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43007 through 43007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (43007 + i + 1) *
      refinedSplineSample (66558 - (43007 + i) + 1)) = 153614543995636635692723240501 := by
  have hc : boundaryPieceBlock 66558 43007 1 334 182 = 153614543995636635692723240501 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43007. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 172545313650861546817440876303554 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43008 through 43134.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (43008 + i + 1) *
      refinedSplineSample (66558 - (43008 + i) + 1)) = 18836513890717006285096341109423 := by
  have hc : boundaryPieceBlock 66558 43008 127 335 182 = 18836513890717006285096341109423 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43134. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 191381827541578553102537217412977 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43135 through 43135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (43135 + i + 1) *
      refinedSplineSample (66558 - (43135 + i) + 1)) = 143065810162087946755460997909 := by
  have hc : boundaryPieceBlock 66558 43135 1 335 181 = 143065810162087946755460997909 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 42112 through 43135. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 191524893351740641049292678410886 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 42112 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_656 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66558 - (42112 + i) + 1)) = 191524893351740641049292678410886 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
