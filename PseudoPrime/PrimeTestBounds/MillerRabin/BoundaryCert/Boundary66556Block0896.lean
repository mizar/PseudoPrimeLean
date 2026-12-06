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
/-- Verify the signed convolution on indices 57472 through 57596.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -189555381519793457791822962 := by
  have hc : boundaryPieceBlock 66556 57472 125 448 69 = -189555381519793457791822962 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57597 through 57599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (57597 + i + 1) *
      refinedSplineSample (66556 - (57597 + i) + 1)) = -5946183418792521646984119 := by
  have hc : boundaryPieceBlock 66556 57597 3 448 68 = -5946183418792521646984119 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57599. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -195501564938585979438807081 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57600 through 57724.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (57600 + i + 1) *
      refinedSplineSample (66556 - (57600 + i) + 1)) = -207596527901382732837975043 := by
  have hc : boundaryPieceBlock 66556 57600 125 449 68 = -207596527901382732837975043 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57724. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -403098092839968712276782124 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57725 through 57727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (57725 + i + 1) *
      refinedSplineSample (66556 - (57725 + i) + 1)) = -3603638686694440278797409 := by
  have hc : boundaryPieceBlock 66556 57725 3 449 67 = -3603638686694440278797409 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57727. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -406701731526663152555579533 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57728 through 57852.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (57728 + i + 1) *
      refinedSplineSample (66556 - (57728 + i) + 1)) = -111006503010785117176955842 := by
  have hc : boundaryPieceBlock 66556 57728 125 450 67 = -111006503010785117176955842 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57852. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -517708234537448269732535375 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57853 through 57855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (57853 + i + 1) *
      refinedSplineSample (66556 - (57853 + i) + 1)) = -1995900789690413496518043 := by
  have hc : boundaryPieceBlock 66556 57853 3 450 66 = -1995900789690413496518043 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57855. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -519704135327138683229053418 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57856 through 57980.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (57856 + i + 1) *
      refinedSplineSample (66556 - (57856 + i) + 1)) = -99016769190795425099790573 := by
  have hc : boundaryPieceBlock 66556 57856 125 451 66 = -99016769190795425099790573 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57980. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -618720904517934108328843991 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57981 through 57983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (57981 + i + 1) *
      refinedSplineSample (66556 - (57981 + i) + 1)) = -2606965981010129971839029 := by
  have hc : boundaryPieceBlock 66556 57981 3 451 65 = -2606965981010129971839029 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57983. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -621327870498944238300683020 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57984 through 58108.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (57984 + i + 1) *
      refinedSplineSample (66556 - (57984 + i) + 1)) = -57320574918501509539160952 := by
  have hc : boundaryPieceBlock 66556 57984 125 452 65 = -57320574918501509539160952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58108. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -678648445417445747839843972 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58109 through 58111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (58109 + i + 1) *
      refinedSplineSample (66556 - (58109 + i) + 1)) = 526097981396807407641566 := by
  have hc : boundaryPieceBlock 66556 58109 3 452 64 = 526097981396807407641566 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58111. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -678122347436048940432202406 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58112 through 58236.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (58112 + i + 1) *
      refinedSplineSample (66556 - (58112 + i) + 1)) = 166812183212289721804221357 := by
  have hc : boundaryPieceBlock 66556 58112 125 453 64 = 166812183212289721804221357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58236. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -511310164223759218627981049 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58237 through 58239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (58237 + i + 1) *
      refinedSplineSample (66556 - (58237 + i) + 1)) = 7592310113617085587407992 := by
  have hc : boundaryPieceBlock 66556 58237 3 453 63 = 7592310113617085587407992 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58239. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -503717854110142133040573057 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58240 through 58364.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (58240 + i + 1) *
      refinedSplineSample (66556 - (58240 + i) + 1)) = 424372231809226082777857481 := by
  have hc : boundaryPieceBlock 66556 58240 125 454 63 = 424372231809226082777857481 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58364. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -79345622300916050262715576 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58365 through 58367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (58365 + i + 1) *
      refinedSplineSample (66556 - (58365 + i) + 1)) = 12247898080667162320884860 := by
  have hc : boundaryPieceBlock 66556 58365 3 454 62 = 12247898080667162320884860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58367. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = -67097724220248887941830716 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58368 through 58492.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (58368 + i + 1) *
      refinedSplineSample (66556 - (58368 + i) + 1)) = 536877379423524953499002627 := by
  have hc : boundaryPieceBlock 66556 58368 125 455 62 = 536877379423524953499002627 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58492. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = 469779655203276065557171911 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58493 through 58495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (58493 + i + 1) *
      refinedSplineSample (66556 - (58493 + i) + 1)) = 13267401963518851844788592 := by
  have hc : boundaryPieceBlock 66556 58493 3 455 61 = 13267401963518851844788592 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58495. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = 483047057166794917401960503 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66556 - (57472 + i) + 1)) = 483047057166794917401960503 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
