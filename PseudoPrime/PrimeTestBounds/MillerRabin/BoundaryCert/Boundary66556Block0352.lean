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
/-- Verify the signed convolution on indices 22656 through 22780.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 11275303071024032383926817673758 := by
  have hc : boundaryPieceBlock 66556 22656 125 176 341 = 11275303071024032383926817673758 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22781 through 22783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (22781 + i + 1) *
      refinedSplineSample (66556 - (22781 + i) + 1)) = 283742993166896493834654502214 := by
  have hc : boundaryPieceBlock 66556 22781 3 176 340 = 283742993166896493834654502214 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22783. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 11559046064190928877761472175972 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22784 through 22908.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (22784 + i + 1) *
      refinedSplineSample (66556 - (22784 + i) + 1)) = 12384336624562213186520087344062 := by
  have hc : boundaryPieceBlock 66556 22784 125 177 340 = 12384336624562213186520087344062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22908. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 23943382688753142064281559520034 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22909 through 22911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (22909 + i + 1) *
      refinedSplineSample (66556 - (22909 + i) + 1)) = 310880324331266896519351123978 := by
  have hc : boundaryPieceBlock 66556 22909 3 177 339 = 310880324331266896519351123978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22911. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 24254263013084408960800910644012 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22912 through 23036.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (22912 + i + 1) *
      refinedSplineSample (66556 - (22912 + i) + 1)) = 13536159321900837776615335156816 := by
  have hc : boundaryPieceBlock 66556 22912 125 178 339 = 13536159321900837776615335156816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23036. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 37790422334985246737416245800828 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23037 through 23039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (23037 + i + 1) *
      refinedSplineSample (66556 - (23037 + i) + 1)) = 339022771952800421502710436016 := by
  have hc : boundaryPieceBlock 66556 23037 3 178 338 = 339022771952800421502710436016 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23039. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 38129445106938047158918956236844 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23040 through 23164.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (23040 + i + 1) *
      refinedSplineSample (66556 - (23040 + i) + 1)) = 14728887029683336635632862500801 := by
  have hc : boundaryPieceBlock 66556 23040 125 179 338 = 14728887029683336635632862500801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23164. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 52858332136621383794551818737645 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23165 through 23167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (23165 + i + 1) *
      refinedSplineSample (66556 - (23165 + i) + 1)) = 368122721480014409650167686790 := by
  have hc : boundaryPieceBlock 66556 23165 3 179 337 = 368122721480014409650167686790 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23167. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 53226454858101398204201986424435 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23168 through 23292.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (23168 + i + 1) *
      refinedSplineSample (66556 - (23168 + i) + 1)) = 15960434438492543907627537178759 := by
  have hc : boundaryPieceBlock 66556 23168 125 180 337 = 15960434438492543907627537178759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23292. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 69186889296593942111829523603194 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23293 through 23295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (23293 + i + 1) *
      refinedSplineSample (66556 - (23293 + i) + 1)) = 398127732536739132996856526060 := by
  have hc : boundaryPieceBlock 66556 23293 3 180 336 = 398127732536739132996856526060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23295. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 69585017029130681244826380129254 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23296 through 23420.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (23296 + i + 1) *
      refinedSplineSample (66556 - (23296 + i) + 1)) = 17228524061743781160156958677136 := by
  have hc : boundaryPieceBlock 66556 23296 125 181 336 = 17228524061743781160156958677136 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23420. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 86813541090874462404983338806390 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23421 through 23423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (23421 + i + 1) *
      refinedSplineSample (66556 - (23421 + i) + 1)) = 428981040758727786531647220552 := by
  have hc : boundaryPieceBlock 66556 23421 3 181 335 = 428981040758727786531647220552 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23423. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 87242522131633190191514986026942 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23424 through 23548.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (23424 + i + 1) *
      refinedSplineSample (66556 - (23424 + i) + 1)) = 18530716236056321420569483622992 := by
  have hc : boundaryPieceBlock 66556 23424 125 182 335 = 18530716236056321420569483622992 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23548. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 105773238367689511612084469649934 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23549 through 23551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (23549 + i + 1) *
      refinedSplineSample (66556 - (23549 + i) + 1)) = 460622397821326246449130799453 := by
  have hc : boundaryPieceBlock 66556 23549 3 182 334 = 460622397821326246449130799453 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23551. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 106233860765510837858533600449387 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23552 through 23676.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (23552 + i + 1) *
      refinedSplineSample (66556 - (23552 + i) + 1)) = 19864431108507649680983181419631 := by
  have hc : boundaryPieceBlock 66556 23552 125 183 334 = 19864431108507649680983181419631 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23676. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 126098291874018487539516781869018 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23677 through 23679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (23677 + i + 1) *
      refinedSplineSample (66556 - (23677 + i) + 1)) = 492988264466989470256548704094 := by
  have hc : boundaryPieceBlock 66556 23677 3 183 333 = 492988264466989470256548704094 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23679. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 126591280138485477009773330573112 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66556 - (22656 + i) + 1)) = 126591280138485477009773330573112 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
