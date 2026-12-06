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
/-- Verify the signed convolution on indices 65664 through 65789.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 60673676150941069730763769 := by
  have hc : boundaryPieceBlock 66557 65664 126 512 5 = 60673676150941069730763769 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65790 through 65791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (65790 + i + 1) *
      refinedSplineSample (66557 - (65790 + i) + 1)) = 1300487299030545040241142 := by
  have hc : boundaryPieceBlock 66557 65790 2 512 4 = 1300487299030545040241142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65791. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 61974163449971614771004911 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65792 through 65917.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (65792 + i + 1) *
      refinedSplineSample (66557 - (65792 + i) + 1)) = 100225425359352562679736162 := by
  have hc : boundaryPieceBlock 66557 65792 126 513 4 = 100225425359352562679736162 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65917. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 162199588809324177450741073 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65918 through 65919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (65918 + i + 1) *
      refinedSplineSample (66557 - (65918 + i) + 1)) = 1830436967196709852734946 := by
  have hc : boundaryPieceBlock 66557 65918 2 513 3 = 1830436967196709852734946 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65919. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 164030025776520887303476019 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65920 through 66045.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (65920 + i + 1) *
      refinedSplineSample (66557 - (65920 + i) + 1)) = 121261510592254740471471240 := by
  have hc : boundaryPieceBlock 66557 65920 126 514 3 = 121261510592254740471471240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66045. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 285291536368775627774947259 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66046 through 66047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (66046 + i + 1) *
      refinedSplineSample (66557 - (66046 + i) + 1)) = 1922692589499980897942963 := by
  have hc : boundaryPieceBlock 66557 66046 2 514 2 = 1922692589499980897942963 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66047. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 287214228958275608672890222 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66048 through 66173.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (66048 + i + 1) *
      refinedSplineSample (66557 - (66048 + i) + 1)) = 104296644269009371632770065 := by
  have hc : boundaryPieceBlock 66557 66048 126 515 2 = 104296644269009371632770065 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66173. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 391510873227284980305660287 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66174 through 66175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (66174 + i + 1) *
      refinedSplineSample (66557 - (66174 + i) + 1)) = 1339856001190497314615373 := by
  have hc : boundaryPieceBlock 66557 66174 2 515 1 = 1339856001190497314615373 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66175. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 392850729228475477620275660 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66176 through 66301.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (66176 + i + 1) *
      refinedSplineSample (66557 - (66176 + i) + 1)) = 76289002113616799446064558 := by
  have hc : boundaryPieceBlock 66557 66176 126 516 1 = 76289002113616799446064558 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66301. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 469139731342092277066340218 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66302 through 66303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (66302 + i + 1) *
      refinedSplineSample (66557 - (66302 + i) + 1)) = 744107126362940998454751 := by
  have hc : boundaryPieceBlock 66557 66302 2 516 0 = 744107126362940998454751 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66303. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 469883838468455218064794969 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 254 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66304 through 66557.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 254, refinedSplineSample (66304 + i + 1) *
      refinedSplineSample (66557 - (66304 + i) + 1)) = -268894639777291652604130930 := by
  have hc : boundaryPieceBlock 66557 66304 254 517 0 = -268894639777291652604130930 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66557. -/
private theorem through10 : (∑ i ∈ Finset.range 894, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 200989198691163565460664039 := by
  rw [show (894 : ℕ) = 640 + 254 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 65664 through 66557.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_1024 :
    (∑ i ∈ Finset.range 894, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66557 - (65664 + i) + 1)) = 200989198691163565460664039 :=
  through10

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
