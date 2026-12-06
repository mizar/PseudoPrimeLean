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

-- Reduction traverses 256 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 0 through 255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 256, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -268124345950645999153384151 := by
  have hc : boundaryPieceBlock 66559 0 256 0 517 = -268124345950645999153384151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 256 through 383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (256 + i + 1) *
      refinedSplineSample (66559 - (256 + i) + 1)) = 77621274653800538629571754 := by
  have hc : boundaryPieceBlock 66559 256 128 1 516 = 77621274653800538629571754 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 383. -/
private theorem through1 : (∑ i ∈ Finset.range 384, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -190503071296845460523812397 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 384 through 511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (384 + i + 1) *
      refinedSplineSample (66559 - (384 + i) + 1)) = 106208964317506163047999247 := by
  have hc : boundaryPieceBlock 66559 384 128 2 515 = 106208964317506163047999247 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 511. -/
private theorem through2 : (∑ i ∈ Finset.range 512, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -84294106979339297475813150 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 512 through 639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (512 + i + 1) *
      refinedSplineSample (66559 - (512 + i) + 1)) = 123079928277989072216221466 := by
  have hc : boundaryPieceBlock 66559 512 128 3 514 = 123079928277989072216221466 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 639. -/
private theorem through3 : (∑ i ∈ Finset.range 640, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 38785821298649774740408316 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 640 through 767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (640 + i + 1) *
      refinedSplineSample (66559 - (640 + i) + 1)) = 101515998355199801744727369 := by
  have hc : boundaryPieceBlock 66559 640 128 4 513 = 101515998355199801744727369 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 767. -/
private theorem through4 : (∑ i ∈ Finset.range 768, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 140301819653849576485135685 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 768 through 895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (768 + i + 1) *
      refinedSplineSample (66559 - (768 + i) + 1)) = 61277336061259219366518455 := by
  have hc : boundaryPieceBlock 66559 768 128 5 512 = 61277336061259219366518455 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 895. -/
private theorem through5 : (∑ i ∈ Finset.range 896, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 201579155715108795851654140 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 896 through 1023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (896 + i + 1) *
      refinedSplineSample (66559 - (896 + i) + 1)) = 15381749442328897359462860 := by
  have hc : boundaryPieceBlock 66559 896 128 6 511 = 15381749442328897359462860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1023. -/
private theorem through6 : (∑ i ∈ Finset.range 1024, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 216960905157437693211117000 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1024 through 1151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (1024 + i + 1) *
      refinedSplineSample (66559 - (1024 + i) + 1)) = -27853342176465859895469382 := by
  have hc : boundaryPieceBlock 66559 1024 128 7 510 = -27853342176465859895469382 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1151. -/
private theorem through7 : (∑ i ∈ Finset.range 1152, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 189107562980971833315647618 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1152 through 1279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66559 - (1152 + i) + 1)) = -61051239352628668126547556 := by
  have hc : boundaryPieceBlock 66559 1152 128 8 509 = -61051239352628668126547556 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1279. -/
private theorem through8 : (∑ i ∈ Finset.range 1280, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 128056323628343165189100062 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1280 through 1407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (1280 + i + 1) *
      refinedSplineSample (66559 - (1280 + i) + 1)) = -79621371316013218644122129 := by
  have hc : boundaryPieceBlock 66559 1280 128 9 508 = -79621371316013218644122129 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1407. -/
private theorem through9 : (∑ i ∈ Finset.range 1408, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = 48434952312329946544977933 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1408 through 1535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (1408 + i + 1) *
      refinedSplineSample (66559 - (1408 + i) + 1)) = -82108233171330359202581591 := by
  have hc : boundaryPieceBlock 66559 1408 128 10 507 = -82108233171330359202581591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1535. -/
private theorem through10 : (∑ i ∈ Finset.range 1536, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -33673280859000412657603658 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1536 through 1663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (1536 + i + 1) *
      refinedSplineSample (66559 - (1536 + i) + 1)) = -72724722129662752561086698 := by
  have hc : boundaryPieceBlock 66559 1536 128 11 506 = -72724722129662752561086698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1663. -/
private theorem through11 : (∑ i ∈ Finset.range 1664, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -106398002988663165218690356 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1664 through 1791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (1664 + i + 1) *
      refinedSplineSample (66559 - (1664 + i) + 1)) = -56520159489647681397889244 := by
  have hc : boundaryPieceBlock 66559 1664 128 12 505 = -56520159489647681397889244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1791. -/
private theorem through12 : (∑ i ∈ Finset.range 1792, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -162918162478310846616579600 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1792 through 1919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (1792 + i + 1) *
      refinedSplineSample (66559 - (1792 + i) + 1)) = -34564080149961486222631556 := by
  have hc : boundaryPieceBlock 66559 1792 128 13 504 = -34564080149961486222631556 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 1919. -/
private theorem through13 : (∑ i ∈ Finset.range 1920, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -197482242628272332839211156 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1920 through 2047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (1920 + i + 1) *
      refinedSplineSample (66559 - (1920 + i) + 1)) = -11000253277567573336377320 := by
  have hc : boundaryPieceBlock 66559 1920 128 14 503 = -11000253277567573336377320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 2047. -/
private theorem through14 : (∑ i ∈ Finset.range 2048, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -208482495905839906175588476 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2048 through 2175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (2048 + i + 1) *
      refinedSplineSample (66559 - (2048 + i) + 1)) = 10591036687433706011851583 := by
  have hc : boundaryPieceBlock 66559 2048 128 15 502 = 10591036687433706011851583 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 0 through 2175. -/
private theorem through15 : (∑ i ∈ Finset.range 2176, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -197891459218406200163736893 := by
  rw [show (2176 : ℕ) = 2048 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 0 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_0 :
    (∑ i ∈ Finset.range 2176, refinedSplineSample (0 + i + 1) *
      refinedSplineSample (66559 - (0 + i) + 1)) = -197891459218406200163736893 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
