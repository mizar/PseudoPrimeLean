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
/-- Verify the signed convolution on indices 63616 through 63741.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 59176703227793167454345186 := by
  have hc : boundaryPieceBlock 66557 63616 126 496 21 = 59176703227793167454345186 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63742 through 63743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (63742 + i + 1) *
      refinedSplineSample (66557 - (63742 + i) + 1)) = 993517378763236759568640 := by
  have hc : boundaryPieceBlock 66557 63742 2 496 20 = 993517378763236759568640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63743. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 60170220606556404213913826 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63744 through 63869.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (63744 + i + 1) *
      refinedSplineSample (66557 - (63744 + i) + 1)) = 63437292679418923313135684 := by
  have hc : boundaryPieceBlock 66557 63744 126 497 20 = 63437292679418923313135684 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63869. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 123607513285975327527049510 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63870 through 63871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (63870 + i + 1) *
      refinedSplineSample (66557 - (63870 + i) + 1)) = 1001204470407275267050926 := by
  have hc : boundaryPieceBlock 66557 63870 2 497 19 = 1001204470407275267050926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63871. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 124608717756382602794100436 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63872 through 63997.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (63872 + i + 1) *
      refinedSplineSample (66557 - (63872 + i) + 1)) = 60329648258531109057900090 := by
  have hc : boundaryPieceBlock 66557 63872 126 498 19 = 60329648258531109057900090 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63997. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 184938366014913711852000526 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63998 through 63999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (63998 + i + 1) *
      refinedSplineSample (66557 - (63998 + i) + 1)) = 901557733658283800570385 := by
  have hc : boundaryPieceBlock 66557 63998 2 498 18 = 901557733658283800570385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63999. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 185839923748571995652570911 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64000 through 64125.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (64000 + i + 1) *
      refinedSplineSample (66557 - (64000 + i) + 1)) = 52544626414148924093580329 := by
  have hc : boundaryPieceBlock 66557 64000 126 499 18 = 52544626414148924093580329 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64125. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 238384550162720919746151240 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64126 through 64127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (64126 + i + 1) *
      refinedSplineSample (66557 - (64126 + i) + 1)) = 760214797412666927790400 := by
  have hc : boundaryPieceBlock 66557 64126 2 499 17 = 760214797412666927790400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64127. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 239144764960133586673941640 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64128 through 64253.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (64128 + i + 1) *
      refinedSplineSample (66557 - (64128 + i) + 1)) = 42697099292371797832662025 := by
  have hc : boundaryPieceBlock 66557 64128 126 500 17 = 42697099292371797832662025 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64253. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 281841864252505384506603665 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64254 through 64255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (64254 + i + 1) *
      refinedSplineSample (66557 - (64254 + i) + 1)) = 584763382722708468969066 := by
  have hc : boundaryPieceBlock 66557 64254 2 500 16 = 584763382722708468969066 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64255. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 282426627635228092975572731 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64256 through 64381.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (64256 + i + 1) *
      refinedSplineSample (66557 - (64256 + i) + 1)) = 28950830760982654149582367 := by
  have hc : boundaryPieceBlock 66557 64256 126 501 16 = 28950830760982654149582367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64381. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 311377458396210747125155098 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64382 through 64383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (64382 + i + 1) *
      refinedSplineSample (66557 - (64382 + i) + 1)) = 321708217539221944374055 := by
  have hc : boundaryPieceBlock 66557 64382 2 501 15 = 321708217539221944374055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64383. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 311699166613749969069529153 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64384 through 64509.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (64384 + i + 1) *
      refinedSplineSample (66557 - (64384 + i) + 1)) = 10270362803032450921203227 := by
  have hc : boundaryPieceBlock 66557 64384 126 502 15 = 10270362803032450921203227 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64509. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 321969529416782419990732380 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64510 through 64511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (64510 + i + 1) *
      refinedSplineSample (66557 - (64510 + i) + 1)) = -2774186809506603827807 := by
  have hc : boundaryPieceBlock 66557 64510 2 502 14 = -2774186809506603827807 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64511. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 321966755229972913386904573 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64512 through 64637.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (64512 + i + 1) *
      refinedSplineSample (66557 - (64512 + i) + 1)) = -10998553387651419254682765 := by
  have hc : boundaryPieceBlock 66557 64512 126 503 14 = -10998553387651419254682765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64637. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 310968201842321494132221808 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64638 through 64639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (64638 + i + 1) *
      refinedSplineSample (66557 - (64638 + i) + 1)) = -351231805772861247129396 := by
  have hc : boundaryPieceBlock 66557 64638 2 503 13 = -351231805772861247129396 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64639. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 310616970036548632885092412 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66557 - (63616 + i) + 1)) = 310616970036548632885092412 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
