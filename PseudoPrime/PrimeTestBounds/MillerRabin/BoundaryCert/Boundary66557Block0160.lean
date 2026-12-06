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
/-- Verify the signed convolution on indices 10368 through 10493.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 1904092007569221634030887950 := by
  have hc : boundaryPieceBlock 66557 10368 126 80 437 = 1904092007569221634030887950 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10494 through 10495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (10494 + i + 1) *
      refinedSplineSample (66557 - (10494 + i) + 1)) = 27773968957984292585898614 := by
  have hc : boundaryPieceBlock 66557 10494 2 80 436 = 27773968957984292585898614 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10495. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 1931865976527205926616786564 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10496 through 10621.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (10496 + i + 1) *
      refinedSplineSample (66557 - (10496 + i) + 1)) = 1581102647262698887191800221 := by
  have hc : boundaryPieceBlock 66557 10496 126 81 436 = 1581102647262698887191800221 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10621. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 3512968623789904813808586785 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10622 through 10623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (10622 + i + 1) *
      refinedSplineSample (66557 - (10622 + i) + 1)) = 22361183874270610036664198 := by
  have hc : boundaryPieceBlock 66557 10622 2 81 435 = 22361183874270610036664198 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10623. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 3535329807664175423845250983 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10624 through 10749.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (10624 + i + 1) *
      refinedSplineSample (66557 - (10624 + i) + 1)) = 1235474134924121588856549926 := by
  have hc : boundaryPieceBlock 66557 10624 126 82 435 = 1235474134924121588856549926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10749. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 4770803942588297012701800909 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10750 through 10751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (10750 + i + 1) *
      refinedSplineSample (66557 - (10750 + i) + 1)) = 16945313016118949994386220 := by
  have hc : boundaryPieceBlock 66557 10750 2 82 434 = 16945313016118949994386220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10751. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 4787749255604415962696187129 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10752 through 10877.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (10752 + i + 1) *
      refinedSplineSample (66557 - (10752 + i) + 1)) = 921104097075215917801688112 := by
  have hc : boundaryPieceBlock 66557 10752 126 83 434 = 921104097075215917801688112 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10877. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 5708853352679631880497875241 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10878 through 10879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (10878 + i + 1) *
      refinedSplineSample (66557 - (10878 + i) + 1)) = 12553765882523421401840754 := by
  have hc : boundaryPieceBlock 66557 10878 2 83 433 = 12553765882523421401840754 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10879. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 5721407118562155301899715995 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10880 through 11005.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (10880 + i + 1) *
      refinedSplineSample (66557 - (10880 + i) + 1)) = 703321156234953199029061329 := by
  have hc : boundaryPieceBlock 66557 10880 126 84 433 = 703321156234953199029061329 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11005. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 6424728274797108500928777324 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11006 through 11007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (11006 + i + 1) *
      refinedSplineSample (66557 - (11006 + i) + 1)) = 10190509146185564276414040 := by
  have hc : boundaryPieceBlock 66557 11006 2 84 432 = 10190509146185564276414040 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11007. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 6434918783943294065205191364 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11008 through 11133.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (11008 + i + 1) *
      refinedSplineSample (66557 - (11008 + i) + 1)) = 641019340906962674045426662 := by
  have hc : boundaryPieceBlock 66557 11008 126 85 432 = 641019340906962674045426662 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11133. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 7075938124850256739250618026 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11134 through 11135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (11134 + i + 1) *
      refinedSplineSample (66557 - (11134 + i) + 1)) = 10726248692042095645388591 := by
  have hc : boundaryPieceBlock 66557 11134 2 85 431 = 10726248692042095645388591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11135. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 7086664373542298834896006617 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11136 through 11261.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (11136 + i + 1) *
      refinedSplineSample (66557 - (11136 + i) + 1)) = 791224120276307701754502472 := by
  have hc : boundaryPieceBlock 66557 11136 126 86 431 = 791224120276307701754502472 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11261. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 7877888493818606536650509089 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11262 through 11263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (11262 + i + 1) *
      refinedSplineSample (66557 - (11262 + i) + 1)) = 15071535561138292103040220 := by
  have hc : boundaryPieceBlock 66557 11262 2 86 430 = 15071535561138292103040220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11263. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 7892960029379744828753549309 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11264 through 11389.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (11264 + i + 1) *
      refinedSplineSample (66557 - (11264 + i) + 1)) = 1195582926037362440529704350 := by
  have hc : boundaryPieceBlock 66557 11264 126 87 430 = 1195582926037362440529704350 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11389. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 9088542955417107269283253659 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11390 through 11391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (11390 + i + 1) *
      refinedSplineSample (66557 - (11390 + i) + 1)) = 23629705059117151583314232 := by
  have hc : boundaryPieceBlock 66557 11390 2 87 429 = 23629705059117151583314232 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11391. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 9112172660476224420866567891 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66557 - (10368 + i) + 1)) = 9112172660476224420866567891 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
