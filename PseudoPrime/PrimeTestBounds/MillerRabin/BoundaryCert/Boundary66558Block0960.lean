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
/-- Verify the signed convolution on indices 61568 through 61694.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 128674632641270888565551581 := by
  have hc : boundaryPieceBlock 66558 61568 127 480 37 = 128674632641270888565551581 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61695 through 61695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (61695 + i + 1) *
      refinedSplineSample (66558 - (61695 + i) + 1)) = 843078089222439653838059 := by
  have hc : boundaryPieceBlock 66558 61695 1 480 36 = 843078089222439653838059 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61695. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 129517710730493328219389640 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61696 through 61822.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (61696 + i + 1) *
      refinedSplineSample (66558 - (61696 + i) + 1)) = 82068517988325424758267454 := by
  have hc : boundaryPieceBlock 66558 61696 127 481 36 = 82068517988325424758267454 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61822. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 211586228718818752977657094 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61823 through 61823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (61823 + i + 1) *
      refinedSplineSample (66558 - (61823 + i) + 1)) = 440902793782128577028130 := by
  have hc : boundaryPieceBlock 66558 61823 1 481 35 = 440902793782128577028130 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61823. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 212027131512600881554685224 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61824 through 61950.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (61824 + i + 1) *
      refinedSplineSample (66558 - (61824 + i) + 1)) = 28794155631449935034405694 := by
  have hc : boundaryPieceBlock 66558 61824 127 482 35 = 28794155631449935034405694 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61950. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 240821287144050816589090918 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61951 through 61951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (61951 + i + 1) *
      refinedSplineSample (66558 - (61951 + i) + 1)) = 13485370922161956048150 := by
  have hc : boundaryPieceBlock 66558 61951 1 482 34 = 13485370922161956048150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61951. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 240834772514972978545139068 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61952 through 62078.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (61952 + i + 1) *
      refinedSplineSample (66558 - (61952 + i) + 1)) = -23877182292034509395800121 := by
  have hc : boundaryPieceBlock 66558 61952 127 483 34 = -23877182292034509395800121 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62078. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 216957590222938469149338947 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62079 through 62079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (62079 + i + 1) *
      refinedSplineSample (66558 - (62079 + i) + 1)) = -378055448476268298899852 := by
  have hc : boundaryPieceBlock 66558 62079 1 483 33 = -378055448476268298899852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62079. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 216579534774462200850439095 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62080 through 62206.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (62080 + i + 1) *
      refinedSplineSample (66558 - (62080 + i) + 1)) = -67839954317899959694117011 := by
  have hc : boundaryPieceBlock 66558 62080 127 484 33 = -67839954317899959694117011 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62206. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 148739580456562241156322084 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62207 through 62207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (62207 + i + 1) *
      refinedSplineSample (66558 - (62207 + i) + 1)) = -669901896505602155593212 := by
  have hc : boundaryPieceBlock 66558 62207 1 484 32 = -669901896505602155593212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62207. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 148069678560056639000728872 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62208 through 62334.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (62208 + i + 1) *
      refinedSplineSample (66558 - (62208 + i) + 1)) = -95976848789909478336409235 := by
  have hc : boundaryPieceBlock 66558 62208 127 485 32 = -95976848789909478336409235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62334. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 52092829770147160664319637 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62335 through 62335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (62335 + i + 1) *
      refinedSplineSample (66558 - (62335 + i) + 1)) = -819670946478551819771327 := by
  have hc : boundaryPieceBlock 66558 62335 1 485 31 = -819670946478551819771327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62335. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = 51273158823668608844548310 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62336 through 62462.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (62336 + i + 1) *
      refinedSplineSample (66558 - (62336 + i) + 1)) = -107052884816199158686416822 := by
  have hc : boundaryPieceBlock 66558 62336 127 486 31 = -107052884816199158686416822 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62462. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -55779725992530549841868512 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62463 through 62463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (62463 + i + 1) *
      refinedSplineSample (66558 - (62463 + i) + 1)) = -851139221885102370547328 := by
  have hc : boundaryPieceBlock 66558 62463 1 486 30 = -851139221885102370547328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62463. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -56630865214415652212415840 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62464 through 62590.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (62464 + i + 1) *
      refinedSplineSample (66558 - (62464 + i) + 1)) = -106787847870258585480206689 := by
  have hc : boundaryPieceBlock 66558 62464 127 487 30 = -106787847870258585480206689 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62590. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -163418713084674237692622529 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62591 through 62591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (62591 + i + 1) *
      refinedSplineSample (66558 - (62591 + i) + 1)) = -820546918507416238322357 := by
  have hc : boundaryPieceBlock 66558 62591 1 487 29 = -820546918507416238322357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62591. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -164239260003181653930944886 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66558 - (61568 + i) + 1)) = -164239260003181653930944886 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
