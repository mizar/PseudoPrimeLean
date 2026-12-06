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
/-- Verify the signed convolution on indices 61568 through 61693.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 127513442167900537085214994 := by
  have hc : boundaryPieceBlock 66557 61568 126 480 37 = 127513442167900537085214994 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61694 through 61695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (61694 + i + 1) *
      refinedSplineSample (66557 - (61694 + i) + 1)) = 1683322968786886963826333 := by
  have hc : boundaryPieceBlock 66557 61694 2 480 36 = 1683322968786886963826333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61695. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 129196765136687424049041327 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61696 through 61821.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (61696 + i + 1) *
      refinedSplineSample (66557 - (61696 + i) + 1)) = 81232321620026936448126291 := by
  have hc : boundaryPieceBlock 66557 61696 126 481 36 = 81232321620026936448126291 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61821. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 210429086756714360497167618 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61822 through 61823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (61822 + i + 1) *
      refinedSplineSample (66557 - (61822 + i) + 1)) = 878526552875889529276829 := by
  have hc : boundaryPieceBlock 66557 61822 2 481 35 = 878526552875889529276829 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61823. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 211307613309590250026444447 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61824 through 61949.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (61824 + i + 1) *
      refinedSplineSample (66557 - (61824 + i) + 1)) = 28357959402727526336278777 := by
  have hc : boundaryPieceBlock 66557 61824 126 482 35 = 28357959402727526336278777 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61949. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 239665572712317776362723224 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61950 through 61951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (61950 + i + 1) *
      refinedSplineSample (66557 - (61950 + i) + 1)) = 23689706208655334511366 := by
  have hc : boundaryPieceBlock 66557 61950 2 482 34 = 23689706208655334511366 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61951. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 239689262418526431697234590 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61952 through 62077.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (61952 + i + 1) *
      refinedSplineSample (66557 - (61952 + i) + 1)) = -23888551881800134408404568 := by
  have hc : boundaryPieceBlock 66557 61952 126 483 34 = -23888551881800134408404568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62077. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 215800710536726297288830022 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62078 through 62079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (62078 + i + 1) *
      refinedSplineSample (66557 - (62078 + i) + 1)) = -758870635121278615016980 := by
  have hc : boundaryPieceBlock 66557 62078 2 483 33 = -758870635121278615016980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62079. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 215041839901605018673813042 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62080 through 62205.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (62080 + i + 1) *
      refinedSplineSample (66557 - (62080 + i) + 1)) = -67462470194135739587467030 := by
  have hc : boundaryPieceBlock 66557 62080 126 484 33 = -67462470194135739587467030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62205. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 147579369707469279086346012 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62206 through 62207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (62206 + i + 1) *
      refinedSplineSample (66557 - (62206 + i) + 1)) = -1341558754346768257223700 := by
  have hc : boundaryPieceBlock 66557 62206 2 484 32 = -1341558754346768257223700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62207. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 146237810953122510829122312 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62208 through 62333.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (62208 + i + 1) *
      refinedSplineSample (66557 - (62208 + i) + 1)) = -95309911163096735827326997 := by
  have hc : boundaryPieceBlock 66557 62208 126 485 32 = -95309911163096735827326997 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62333. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 50927899790025775001795315 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62334 through 62335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (62334 + i + 1) *
      refinedSplineSample (66557 - (62334 + i) + 1)) = -1640051772181372886308748 := by
  have hc : boundaryPieceBlock 66557 62334 2 485 31 = -1640051772181372886308748 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62335. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = 49287848017844402115486567 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62336 through 62461.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (62336 + i + 1) *
      refinedSplineSample (66557 - (62336 + i) + 1)) = -106237771368734789622168575 := by
  have hc : boundaryPieceBlock 66557 62336 126 486 31 = -106237771368734789622168575 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62461. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -56949923350890387506682008 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62462 through 62463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (62462 + i + 1) *
      refinedSplineSample (66557 - (62462 + i) + 1)) = -1702357025672992287911952 := by
  have hc : boundaryPieceBlock 66557 62462 2 486 30 = -1702357025672992287911952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62463. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -58652280376563379794593960 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62464 through 62589.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (62464 + i + 1) *
      refinedSplineSample (66557 - (62464 + i) + 1)) = -105941886031523245241190107 := by
  have hc : boundaryPieceBlock 66557 62464 126 487 30 = -105941886031523245241190107 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62589. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -164594166408086625035784067 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62590 through 62591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (62590 + i + 1) *
      refinedSplineSample (66557 - (62590 + i) + 1)) = -1640759065001161854268471 := by
  have hc : boundaryPieceBlock 66557 62590 2 487 29 = -1640759065001161854268471 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62591. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -166234925473087786890052538 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66557 - (61568 + i) + 1)) = -166234925473087786890052538 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
