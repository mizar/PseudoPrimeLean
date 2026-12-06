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
/-- Verify the signed convolution on indices 4224 through 4350.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -95976848789909478336409235 := by
  have hc : boundaryPieceBlock 66558 4224 127 32 485 = -95976848789909478336409235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4351 through 4351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (4351 + i + 1) *
      refinedSplineSample (66558 - (4351 + i) + 1)) = -669901896505602155593212 := by
  have hc : boundaryPieceBlock 66558 4351 1 32 484 = -669901896505602155593212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4351. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -96646750686415080492002447 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4352 through 4478.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (4352 + i + 1) *
      refinedSplineSample (66558 - (4352 + i) + 1)) = -67839954317899959694117011 := by
  have hc : boundaryPieceBlock 66558 4352 127 33 484 = -67839954317899959694117011 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4478. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -164486705004315040186119458 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4479 through 4479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (4479 + i + 1) *
      refinedSplineSample (66558 - (4479 + i) + 1)) = -378055448476268298899852 := by
  have hc : boundaryPieceBlock 66558 4479 1 33 483 = -378055448476268298899852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4479. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -164864760452791308485019310 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4480 through 4606.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (4480 + i + 1) *
      refinedSplineSample (66558 - (4480 + i) + 1)) = -23877182292034509395800121 := by
  have hc : boundaryPieceBlock 66558 4480 127 34 483 = -23877182292034509395800121 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4606. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -188741942744825817880819431 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4607 through 4607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (4607 + i + 1) *
      refinedSplineSample (66558 - (4607 + i) + 1)) = 13485370922161956048150 := by
  have hc : boundaryPieceBlock 66558 4607 1 34 482 = 13485370922161956048150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4607. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -188728457373903655924771281 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4608 through 4734.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (4608 + i + 1) *
      refinedSplineSample (66558 - (4608 + i) + 1)) = 28794155631449935034405694 := by
  have hc : boundaryPieceBlock 66558 4608 127 35 482 = 28794155631449935034405694 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4734. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -159934301742453720890365587 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4735 through 4735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (4735 + i + 1) *
      refinedSplineSample (66558 - (4735 + i) + 1)) = 440902793782128577028130 := by
  have hc : boundaryPieceBlock 66558 4735 1 35 481 = 440902793782128577028130 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4735. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -159493398948671592313337457 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4736 through 4862.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (4736 + i + 1) *
      refinedSplineSample (66558 - (4736 + i) + 1)) = 82068517988325424758267454 := by
  have hc : boundaryPieceBlock 66558 4736 127 36 481 = 82068517988325424758267454 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4862. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -77424880960346167555070003 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4863 through 4863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (4863 + i + 1) *
      refinedSplineSample (66558 - (4863 + i) + 1)) = 843078089222439653838059 := by
  have hc : boundaryPieceBlock 66558 4863 1 36 480 = 843078089222439653838059 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4863. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = -76581802871123727901231944 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4864 through 4990.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (4864 + i + 1) *
      refinedSplineSample (66558 - (4864 + i) + 1)) = 128674632641270888565551581 := by
  have hc : boundaryPieceBlock 66558 4864 127 37 480 = 128674632641270888565551581 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4990. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 52092829770147160664319637 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4991 through 4991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (4991 + i + 1) *
      refinedSplineSample (66558 - (4991 + i) + 1)) = 1169646410123476517389357 := by
  have hc : boundaryPieceBlock 66558 4991 1 37 479 = 1169646410123476517389357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4991. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 53262476180270637181708994 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4992 through 5118.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (4992 + i + 1) *
      refinedSplineSample (66558 - (4992 + i) + 1)) = 164915798631257170645272036 := by
  have hc : boundaryPieceBlock 66558 4992 127 38 479 = 164915798631257170645272036 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5118. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 218178274811527807826981030 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5119 through 5119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (5119 + i + 1) *
      refinedSplineSample (66558 - (5119 + i) + 1)) = 1409645049261804033266844 := by
  have hc : boundaryPieceBlock 66558 5119 1 38 478 = 1409645049261804033266844 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5119. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 219587919860789611860247874 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5120 through 5246.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (5120 + i + 1) *
      refinedSplineSample (66558 - (5120 + i) + 1)) = 187699230602308330812130733 := by
  have hc : boundaryPieceBlock 66558 5120 127 39 478 = 187699230602308330812130733 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5246. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 407287150463097942672378607 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5247 through 5247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (5247 + i + 1) *
      refinedSplineSample (66558 - (5247 + i) + 1)) = 1523494524025567113839424 := by
  have hc : boundaryPieceBlock 66558 5247 1 39 477 = 1523494524025567113839424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5247. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 408810644987123509786218031 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66558 - (4224 + i) + 1)) = 408810644987123509786218031 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
