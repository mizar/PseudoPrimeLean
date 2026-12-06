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
/-- Verify the signed convolution on indices 53376 through 53503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 9971569416086891976272031216 := by
  have hc : boundaryPieceBlock 66559 53376 128 416 101 = 9971569416086891976272031216 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53504 through 53631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (53504 + i + 1) *
      refinedSplineSample (66559 - (53504 + i) + 1)) = 11949432449810120878400527567 := by
  have hc : boundaryPieceBlock 66559 53504 128 417 100 = 11949432449810120878400527567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53631. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 21921001865897012854672558783 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53632 through 53759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (53632 + i + 1) *
      refinedSplineSample (66559 - (53632 + i) + 1)) = 13206533859912111924531067443 := by
  have hc : boundaryPieceBlock 66559 53632 128 418 99 = 13206533859912111924531067443 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53759. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 35127535725809124779203626226 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53760 through 53887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (53760 + i + 1) *
      refinedSplineSample (66559 - (53760 + i) + 1)) = 13774183704100409813334963169 := by
  have hc : boundaryPieceBlock 66559 53760 128 419 98 = 13774183704100409813334963169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53887. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 48901719429909534592538589395 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53888 through 54015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (53888 + i + 1) *
      refinedSplineSample (66559 - (53888 + i) + 1)) = 13708201456923486289095419022 := by
  have hc : boundaryPieceBlock 66559 53888 128 420 97 = 13708201456923486289095419022 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54015. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 62609920886833020881634008417 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54016 through 54143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (54016 + i + 1) *
      refinedSplineSample (66559 - (54016 + i) + 1)) = 13084209097512160976663495537 := by
  have hc : boundaryPieceBlock 66559 54016 128 421 96 = 13084209097512160976663495537 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54143. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 75694129984345181858297503954 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54144 through 54271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (54144 + i + 1) *
      refinedSplineSample (66559 - (54144 + i) + 1)) = 12008665486349966110699516800 := by
  have hc : boundaryPieceBlock 66559 54144 128 422 95 = 12008665486349966110699516800 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54271. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 87702795470695147968997020754 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54272 through 54399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (54272 + i + 1) *
      refinedSplineSample (66559 - (54272 + i) + 1)) = 10605408929646286430485468239 := by
  have hc : boundaryPieceBlock 66559 54272 128 423 94 = 10605408929646286430485468239 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54399. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 98308204400341434399482488993 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54400 through 54527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66559 - (54400 + i) + 1)) = 9002949687483029695220781679 := by
  have hc : boundaryPieceBlock 66559 54400 128 424 93 = 9002949687483029695220781679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54527. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 107311154087824464094703270672 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54528 through 54655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (54528 + i + 1) *
      refinedSplineSample (66559 - (54528 + i) + 1)) = 7325457337135142033214224576 := by
  have hc : boundaryPieceBlock 66559 54528 128 425 92 = 7325457337135142033214224576 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54655. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 114636611424959606127917495248 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54656 through 54783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (54656 + i + 1) *
      refinedSplineSample (66559 - (54656 + i) + 1)) = 5687845248790836483164319459 := by
  have hc : boundaryPieceBlock 66559 54656 128 426 91 = 5687845248790836483164319459 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54783. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 120324456673750442611081814707 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54784 through 54911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (54784 + i + 1) *
      refinedSplineSample (66559 - (54784 + i) + 1)) = 4191230987720359411527768892 := by
  have hc : boundaryPieceBlock 66559 54784 128 427 90 = 4191230987720359411527768892 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54911. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 124515687661470802022609583599 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54912 through 55039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (54912 + i + 1) *
      refinedSplineSample (66559 - (54912 + i) + 1)) = 2913427600539223604043677917 := by
  have hc : boundaryPieceBlock 66559 54912 128 428 89 = 2913427600539223604043677917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 55039. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 127429115262010025626653261516 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55040 through 55167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (55040 + i + 1) *
      refinedSplineSample (66559 - (55040 + i) + 1)) = 1915108462860601356015199378 := by
  have hc : boundaryPieceBlock 66559 55040 128 429 88 = 1915108462860601356015199378 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 55167. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 129344223724870626982668460894 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55168 through 55295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (55168 + i + 1) *
      refinedSplineSample (66559 - (55168 + i) + 1)) = 1219093581821191505364128003 := by
  have hc : boundaryPieceBlock 66559 55168 128 430 87 = 1219093581821191505364128003 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 55295. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 130563317306691818488032588897 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55296 through 55423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (55296 + i + 1) *
      refinedSplineSample (66559 - (55296 + i) + 1)) = 806216923843693994397225917 := by
  have hc : boundaryPieceBlock 66559 55296 128 431 86 = 806216923843693994397225917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 55423. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 131369534230535512482429814814 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 53376 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_416 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66559 - (53376 + i) + 1)) = 131369534230535512482429814814 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
