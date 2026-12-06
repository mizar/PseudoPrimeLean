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
/-- Verify the signed convolution on indices 32896 through 33022.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 93914931469839266959914893063698 := by
  have hc : boundaryPieceBlock 66558 32896 127 256 261 = 93914931469839266959914893063698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33023 through 33023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (33023 + i + 1) *
      refinedSplineSample (66558 - (33023 + i) + 1)) = 739789316829144680097360823035 := by
  have hc : boundaryPieceBlock 66558 33023 1 256 260 = 739789316829144680097360823035 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33023. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 94654720786668411640012253886733 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33024 through 33150.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (33024 + i + 1) *
      refinedSplineSample (66558 - (33024 + i) + 1)) = 93980654538873111679188674105322 := by
  have hc : boundaryPieceBlock 66558 33024 127 257 260 = 93980654538873111679188674105322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33150. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 188635375325541523319200927992055 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33151 through 33151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (33151 + i + 1) *
      refinedSplineSample (66558 - (33151 + i) + 1)) = 740177548200023448947035647680 := by
  have hc : boundaryPieceBlock 66558 33151 1 257 259 = 740177548200023448947035647680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33151. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 189375552873741546768147963639735 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33152 through 33278.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (33152 + i + 1) *
      refinedSplineSample (66558 - (33152 + i) + 1)) = 94013531692510305719638336106640 := by
  have hc : boundaryPieceBlock 66558 33152 127 258 259 = 94013531692510305719638336106640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33278. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 283389084566251852487786299746375 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33279 through 33279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (33279 + i + 1) *
      refinedSplineSample (66558 - (33279 + i) + 1)) = 740307026715665903548511012689 := by
  have hc : boundaryPieceBlock 66558 33279 1 258 258 = 740307026715665903548511012689 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33279. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 284129391592967518391334810759064 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33280 through 33406.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (33280 + i + 1) *
      refinedSplineSample (66558 - (33280 + i) + 1)) = 94013531692510305719638336106640 := by
  have hc : boundaryPieceBlock 66558 33280 127 259 258 = 94013531692510305719638336106640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33406. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 378142923285477824110973146865704 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33407 through 33407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (33407 + i + 1) *
      refinedSplineSample (66558 - (33407 + i) + 1)) = 740177548200023448947035647680 := by
  have hc : boundaryPieceBlock 66558 33407 1 259 257 = 740177548200023448947035647680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33407. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 378883100833677847559920182513384 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33408 through 33534.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (33408 + i + 1) *
      refinedSplineSample (66558 - (33408 + i) + 1)) = 93980654538873111679188674105322 := by
  have hc : boundaryPieceBlock 66558 33408 127 260 257 = 93980654538873111679188674105322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33534. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 472863755372550959239108856618706 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33535 through 33535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (33535 + i + 1) *
      refinedSplineSample (66558 - (33535 + i) + 1)) = 739789316829144680097360823035 := by
  have hc : boundaryPieceBlock 66558 33535 1 260 256 = 739789316829144680097360823035 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33535. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 473603544689380103919206217441741 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33536 through 33662.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (33536 + i + 1) *
      refinedSplineSample (66558 - (33536 + i) + 1)) = 93914931469839266959914893063698 := by
  have hc : boundaryPieceBlock 66558 33536 127 261 256 = 93914931469839266959914893063698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33662. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 567518476159219370879121110505439 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33663 through 33663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (33663 + i + 1) *
      refinedSplineSample (66558 - (33663 + i) + 1)) = 739142610927525586380888407690 := by
  have hc : boundaryPieceBlock 66558 33663 1 261 255 = 739142610927525586380888407690 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33663. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 568257618770146896465501998913129 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33664 through 33790.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (33664 + i + 1) *
      refinedSplineSample (66558 - (33664 + i) + 1)) = 93816416091906446375404921386008 := by
  have hc : boundaryPieceBlock 66558 33664 127 262 255 = 93816416091906446375404921386008 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33790. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 662074034862053342840906920299137 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33791 through 33791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (33791 + i + 1) *
      refinedSplineSample (66558 - (33791 + i) + 1)) = 738238006616433555578337732760 := by
  have hc : boundaryPieceBlock 66558 33791 1 262 254 = 738238006616433555578337732760 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33791. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 662812272868669776396485258031897 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33792 through 33918.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (33792 + i + 1) *
      refinedSplineSample (66558 - (33792 + i) + 1)) = 93685197020626293387574628810735 := by
  have hc : boundaryPieceBlock 66558 33792 127 263 254 = 93685197020626293387574628810735 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33918. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 756497469889296069784059886842632 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33919 through 33919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (33919 + i + 1) *
      refinedSplineSample (66558 - (33919 + i) + 1)) = 737076268199315584639867964078 := by
  have hc : boundaryPieceBlock 66558 33919 1 263 253 = 737076268199315584639867964078 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33919. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 757234546157495385368699754806710 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66558 - (32896 + i) + 1)) = 757234546157495385368699754806710 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
