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
/-- Verify the signed convolution on indices 43136 through 43261.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 17370864377082109620309311054825 := by
  have hc : boundaryPieceBlock 66557 43136 126 336 181 = 17370864377082109620309311054825 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43262 through 43263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (43262 + i + 1) *
      refinedSplineSample (66557 - (43262 + i) + 1)) = 265488870581551154973881611388 := by
  have hc : boundaryPieceBlock 66557 43262 2 336 180 = 265488870581551154973881611388 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43263. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 17636353247663660775283192666213 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43264 through 43389.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (43264 + i + 1) *
      refinedSplineSample (66557 - (43264 + i) + 1)) = 16092517769278391904640762521643 := by
  have hc : boundaryPieceBlock 66557 43264 126 337 180 = 16092517769278391904640762521643 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43389. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 33728871016942052679923955187856 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43390 through 43391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (43390 + i + 1) *
      refinedSplineSample (66557 - (43390 + i) + 1)) = 245483660423629058291852939873 := by
  have hc : boundaryPieceBlock 66557 43390 2 337 179 = 245483660423629058291852939873 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43391. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 33974354677365681738215808127729 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43392 through 43517.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (43392 + i + 1) *
      refinedSplineSample (66557 - (43392 + i) + 1)) = 14850997947945794871526836512106 := by
  have hc : boundaryPieceBlock 66557 43392 126 338 179 = 14850997947945794871526836512106 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43517. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 48825352625311476609742644639835 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43518 through 43519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (43518 + i + 1) *
      refinedSplineSample (66557 - (43518 + i) + 1)) = 226081706588052169285710525701 := by
  have hc : boundaryPieceBlock 66557 43518 2 338 178 = 226081706588052169285710525701 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43519. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 49051434331899528779028355165536 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43520 through 43645.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (43520 + i + 1) *
      refinedSplineSample (66557 - (43520 + i) + 1)) = 13648601071940692593013915870111 := by
  have hc : boundaryPieceBlock 66557 43520 126 339 178 = 13648601071940692593013915870111 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43645. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 62700035403840221372042271035647 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43646 through 43647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (43646 + i + 1) *
      refinedSplineSample (66557 - (43646 + i) + 1)) = 207317977613677963464370835794 := by
  have hc : boundaryPieceBlock 66557 43646 2 339 177 = 207317977613677963464370835794 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43647. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 62907353381453899335506641871441 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43648 through 43773.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (43648 + i + 1) *
      refinedSplineSample (66557 - (43648 + i) + 1)) = 12487429672525009954857776881972 := by
  have hc : boundaryPieceBlock 66557 43648 126 340 177 = 12487429672525009954857776881972 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43773. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 75394783053978909290364418753413 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43774 through 43775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (43774 + i + 1) *
      refinedSplineSample (66557 - (43774 + i) + 1)) = 189224224984063630890051808563 := by
  have hc : boundaryPieceBlock 66557 43774 2 340 176 = 189224224984063630890051808563 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43775. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 75584007278962972921254470561976 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43776 through 43901.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (43776 + i + 1) *
      refinedSplineSample (66557 - (43776 + i) + 1)) = 11369383491135415957677797005529 := by
  have hc : boundaryPieceBlock 66557 43776 126 341 176 = 11369383491135415957677797005529 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43901. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 86953390770098388878932267567505 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43902 through 43903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (43902 + i + 1) *
      refinedSplineSample (66557 - (43902 + i) + 1)) = 171828985678282243561750258104 := by
  have hc : boundaryPieceBlock 66557 43902 2 341 175 = 171828985678282243561750258104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 43903. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 87125219755776671122494017825609 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43904 through 44029.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (43904 + i + 1) *
      refinedSplineSample (66557 - (43904 + i) + 1)) = 10296151712237720196164206781917 := by
  have hc : boundaryPieceBlock 66557 43904 126 342 175 = 10296151712237720196164206781917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44029. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 97421371468014391318658224607526 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44030 through 44031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (44030 + i + 1) *
      refinedSplineSample (66557 - (44030 + i) + 1)) = 155157353807179631158357977357 := by
  have hc : boundaryPieceBlock 66557 44030 2 342 174 = 155157353807179631158357977357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44031. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 97576528821821570949816582584883 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44032 through 44157.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (44032 + i + 1) *
      refinedSplineSample (66557 - (44032 + i) + 1)) = 9269217202468227171315199060569 := by
  have hc : boundaryPieceBlock 66557 44032 126 343 174 = 9269217202468227171315199060569 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44157. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 106845746024289798121131781645452 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44158 through 44159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (44158 + i + 1) *
      refinedSplineSample (66557 - (44158 + i) + 1)) = 139231236735302940659836512061 := by
  have hc : boundaryPieceBlock 66557 44158 2 343 173 = 139231236735302940659836512061 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 43136 through 44159. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 106984977261025101061791618157513 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 43136 through 44159.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_672 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (43136 + i + 1) *
      refinedSplineSample (66557 - (43136 + i) + 1)) = 106984977261025101061791618157513 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
