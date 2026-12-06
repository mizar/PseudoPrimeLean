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
/-- Verify the signed convolution on indices 4224 through 4349.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -95309911163096735827326997 := by
  have hc : boundaryPieceBlock 66557 4224 126 32 485 = -95309911163096735827326997 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4350 through 4351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (4350 + i + 1) *
      refinedSplineSample (66557 - (4350 + i) + 1)) = -1341558754346768257223700 := by
  have hc : boundaryPieceBlock 66557 4350 2 32 484 = -1341558754346768257223700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4351. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -96651469917443504084550697 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4352 through 4477.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (4352 + i + 1) *
      refinedSplineSample (66557 - (4352 + i) + 1)) = -67462470194135739587467030 := by
  have hc : boundaryPieceBlock 66557 4352 126 33 484 = -67462470194135739587467030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4477. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -164113940111579243672017727 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4478 through 4479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (4478 + i + 1) *
      refinedSplineSample (66557 - (4478 + i) + 1)) = -758870635121278615016980 := by
  have hc : boundaryPieceBlock 66557 4478 2 33 483 = -758870635121278615016980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4479. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -164872810746700522287034707 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4480 through 4605.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (4480 + i + 1) *
      refinedSplineSample (66557 - (4480 + i) + 1)) = -23888551881800134408404568 := by
  have hc : boundaryPieceBlock 66557 4480 126 34 483 = -23888551881800134408404568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4605. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -188761362628500656695439275 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4606 through 4607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (4606 + i + 1) *
      refinedSplineSample (66557 - (4606 + i) + 1)) = 23689706208655334511366 := by
  have hc : boundaryPieceBlock 66557 4606 2 34 482 = 23689706208655334511366 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4607. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -188737672922292001360927909 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4608 through 4733.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (4608 + i + 1) *
      refinedSplineSample (66557 - (4608 + i) + 1)) = 28357959402727526336278777 := by
  have hc : boundaryPieceBlock 66557 4608 126 35 482 = 28357959402727526336278777 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4733. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -160379713519564475024649132 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4734 through 4735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (4734 + i + 1) *
      refinedSplineSample (66557 - (4734 + i) + 1)) = 878526552875889529276829 := by
  have hc : boundaryPieceBlock 66557 4734 2 35 481 = 878526552875889529276829 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4735. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -159501186966688585495372303 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4736 through 4861.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (4736 + i + 1) *
      refinedSplineSample (66557 - (4736 + i) + 1)) = 81232321620026936448126291 := by
  have hc : boundaryPieceBlock 66557 4736 126 36 481 = 81232321620026936448126291 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4861. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -78268865346661649047246012 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4862 through 4863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (4862 + i + 1) *
      refinedSplineSample (66557 - (4862 + i) + 1)) = 1683322968786886963826333 := by
  have hc : boundaryPieceBlock 66557 4862 2 36 480 = 1683322968786886963826333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4863. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = -76585542377874762083419679 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4864 through 4989.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (4864 + i + 1) *
      refinedSplineSample (66557 - (4864 + i) + 1)) = 127513442167900537085214994 := by
  have hc : boundaryPieceBlock 66557 4864 126 37 480 = 127513442167900537085214994 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4989. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 50927899790025775001795315 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4990 through 4991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (4990 + i + 1) *
      refinedSplineSample (66557 - (4990 + i) + 1)) = 2337177062337811255964071 := by
  have hc : boundaryPieceBlock 66557 4990 2 37 479 = 2337177062337811255964071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4991. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 53265076852363586257759386 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4992 through 5117.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (4992 + i + 1) *
      refinedSplineSample (66557 - (4992 + i) + 1)) = 163515576015488213086950067 := by
  have hc : boundaryPieceBlock 66557 4992 126 38 479 = 163515576015488213086950067 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5117. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 216780652867851799344709453 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5118 through 5119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (5118 + i + 1) *
      refinedSplineSample (66557 - (5118 + i) + 1)) = 2817989162696238118926797 := by
  have hc : boundaryPieceBlock 66557 5118 2 38 478 = 2817989162696238118926797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5119. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 219598642030548037463636250 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5120 through 5245.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (5120 + i + 1) *
      refinedSplineSample (66557 - (5120 + i) + 1)) = 186185179710364715134130069 := by
  have hc : boundaryPieceBlock 66557 5120 126 39 478 = 186185179710364715134130069 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5245. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 405783821740912752597766319 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5246 through 5247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (5246 + i + 1) *
      refinedSplineSample (66557 - (5246 + i) + 1)) = 3046784938972361745388980 := by
  have hc : boundaryPieceBlock 66557 5246 2 39 477 = 3046784938972361745388980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5247. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 408830606679885114343155299 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66557 - (4224 + i) + 1)) = 408830606679885114343155299 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
