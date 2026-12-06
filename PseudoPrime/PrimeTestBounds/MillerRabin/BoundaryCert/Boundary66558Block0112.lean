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
/-- Verify the signed convolution on indices 7296 through 7422.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 278915338566300859095671679 := by
  have hc : boundaryPieceBlock 66558 7296 127 56 461 = 278915338566300859095671679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7423 through 7423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (7423 + i + 1) *
      refinedSplineSample (66558 - (7423 + i) + 1)) = 2490910080387753235710927 := by
  have hc : boundaryPieceBlock 66558 7423 1 56 460 = 2490910080387753235710927 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7423. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 281406248646688612331382606 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7424 through 7550.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (7424 + i + 1) *
      refinedSplineSample (66558 - (7424 + i) + 1)) = 359342681266072313641230933 := by
  have hc : boundaryPieceBlock 66558 7424 127 57 460 = 359342681266072313641230933 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7550. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 640748929912760925972613539 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7551 through 7551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (7551 + i + 1) *
      refinedSplineSample (66558 - (7551 + i) + 1)) = 3183333106761754658711319 := by
  have hc : boundaryPieceBlock 66558 7551 1 57 459 = 3183333106761754658711319 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7551. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 643932263019522680631324858 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7552 through 7678.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (7552 + i + 1) *
      refinedSplineSample (66558 - (7552 + i) + 1)) = 454691366781233287322448185 := by
  have hc : boundaryPieceBlock 66558 7552 127 58 459 = 454691366781233287322448185 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7678. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 1098623629800755967953773043 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7679 through 7679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (7679 + i + 1) *
      refinedSplineSample (66558 - (7679 + i) + 1)) = 3955631204443837275143808 := by
  have hc : boundaryPieceBlock 66558 7679 1 58 458 = 3955631204443837275143808 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7679. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 1102579261005199805228916851 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7680 through 7806.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (7680 + i + 1) *
      refinedSplineSample (66558 - (7680 + i) + 1)) = 531020752515961757683045624 := by
  have hc : boundaryPieceBlock 66558 7680 127 59 458 = 531020752515961757683045624 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7806. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 1633600013521161562911962475 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7807 through 7807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (7807 + i + 1) *
      refinedSplineSample (66558 - (7807 + i) + 1)) = 4383024439192806588996375 := by
  have hc : boundaryPieceBlock 66558 7807 1 59 457 = 4383024439192806588996375 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7807. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 1637983037960354369500958850 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7808 through 7934.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (7808 + i + 1) *
      refinedSplineSample (66558 - (7808 + i) + 1)) = 593166815461828144376656171 := by
  have hc : boundaryPieceBlock 66558 7808 127 60 457 = 593166815461828144376656171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7934. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 2231149853422182513877615021 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7935 through 7935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (7935 + i + 1) *
      refinedSplineSample (66558 - (7935 + i) + 1)) = 4885271960691727365551345 := by
  have hc : boundaryPieceBlock 66558 7935 1 60 456 = 4885271960691727365551345 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7935. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 2236035125382874241243166366 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7936 through 8062.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (7936 + i + 1) *
      refinedSplineSample (66558 - (7936 + i) + 1)) = 595402699948221285648499237 := by
  have hc : boundaryPieceBlock 66558 7936 127 61 456 = 595402699948221285648499237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8062. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 2831437825331095526891665603 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8063 through 8063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (8063 + i + 1) *
      refinedSplineSample (66558 - (8063 + i) + 1)) = 4417399994382843624781506 := by
  have hc : boundaryPieceBlock 66558 8063 1 61 455 = 4417399994382843624781506 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8063. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 2835855225325478370516447109 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8064 through 8190.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (8064 + i + 1) *
      refinedSplineSample (66558 - (8064 + i) + 1)) = 544994992641302374291328466 := by
  have hc : boundaryPieceBlock 66558 8064 127 62 455 = 544994992641302374291328466 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8190. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3380850217966780744807775575 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8191 through 8191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (8191 + i + 1) *
      refinedSplineSample (66558 - (8191 + i) + 1)) = 4076665483260105169802280 := by
  have hc : boundaryPieceBlock 66558 8191 1 62 454 = 4076665483260105169802280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8191. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3384926883450040849977577855 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8192 through 8318.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (8192 + i + 1) *
      refinedSplineSample (66558 - (8192 + i) + 1)) = 429407674614382404583023620 := by
  have hc : boundaryPieceBlock 66558 8192 127 63 454 = 429407674614382404583023620 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8318. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3814334558064423254560601475 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8319 through 8319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (8319 + i + 1) *
      refinedSplineSample (66558 - (8319 + i) + 1)) = 2514687825530453660112674 := by
  have hc : boundaryPieceBlock 66558 8319 1 63 453 = 2514687825530453660112674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8319. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3816849245889953708220714149 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66558 - (7296 + i) + 1)) = 3816849245889953708220714149 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
