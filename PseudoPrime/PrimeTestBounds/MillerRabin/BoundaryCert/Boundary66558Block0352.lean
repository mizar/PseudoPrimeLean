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
/-- Verify the signed convolution on indices 22656 through 22782.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 11463526067572019966273328952346 := by
  have hc : boundaryPieceBlock 66558 22656 127 176 341 = 11463526067572019966273328952346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22783 through 22783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (22783 + i + 1) *
      refinedSplineSample (66558 - (22783 + i) + 1)) = 94643231904345628890251711457 := by
  have hc : boundaryPieceBlock 66558 22783 1 176 340 = 94643231904345628890251711457 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22783. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 11558169299476365595163580663803 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22784 through 22910.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (22784 + i + 1) *
      refinedSplineSample (66558 - (22784 + i) + 1)) = 12590587065488987073546667403656 := by
  have hc : boundaryPieceBlock 66558 22784 127 177 340 = 12590587065488987073546667403656 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22910. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 24148756364965352668710248067459 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22911 through 22911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (22911 + i + 1) *
      refinedSplineSample (66558 - (22911 + i) + 1)) = 103691207163774624776939974128 := by
  have hc : boundaryPieceBlock 66558 22911 1 177 339 = 103691207163774624776939974128 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22911. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 24252447572129127293487188041587 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22912 through 23038.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (22912 + i + 1) *
      refinedSplineSample (66558 - (22912 + i) + 1)) = 13761109253688536468978661098888 := by
  have hc : boundaryPieceBlock 66558 22912 127 178 339 = 13761109253688536468978661098888 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23038. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 38013556825817663762465849140475 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23039 through 23039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (23039 + i + 1) *
      refinedSplineSample (66558 - (23039 + i) + 1)) = 113074119926464274740194522620 := by
  have hc : boundaryPieceBlock 66558 23039 1 178 338 = 113074119926464274740194522620 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23039. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 38126630945744128037206043663095 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23040 through 23166.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (23040 + i + 1) *
      refinedSplineSample (66558 - (23040 + i) + 1)) = 14973177274247128761308680793084 := by
  have hc : boundaryPieceBlock 66558 23040 127 179 338 = 14973177274247128761308680793084 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23166. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 53099808219991256798514724456179 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23167 through 23167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (23167 + i + 1) *
      refinedSplineSample (66558 - (23167 + i) + 1)) = 122776090226072342755265457238 := by
  have hc : boundaryPieceBlock 66558 23167 1 179 337 = 122776090226072342755265457238 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23167. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 53222584310217329141269989913417 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23168 through 23294.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (23168 + i + 1) *
      refinedSplineSample (66558 - (23168 + i) + 1)) = 16224671365818170472172105211716 := by
  have hc : boundaryPieceBlock 66558 23168 127 180 337 = 16224671365818170472172105211716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23294. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 69447255676035499613442095125133 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23295 through 23295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (23295 + i + 1) *
      refinedSplineSample (66558 - (23295 + i) + 1)) = 132779629652510684528098869483 := by
  have hc : boundaryPieceBlock 66558 23295 1 180 336 = 132779629652510684528098869483 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23295. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 69580035305688010297970193994616 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23296 through 23422.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (23296 + i + 1) *
      refinedSplineSample (66558 - (23296 + i) + 1)) = 17513276690726623333491690512005 := by
  have hc : boundaryPieceBlock 66558 23296 127 181 336 = 17513276690726623333491690512005 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23422. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 87093311996414633631461884506621 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23423 through 23423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (23423 + i + 1) *
      refinedSplineSample (66558 - (23423 + i) + 1)) = 143065810162087946755460997909 := by
  have hc : boundaryPieceBlock 66558 23423 1 181 335 = 143065810162087946755460997909 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23423. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 87236377806576721578217345504530 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23424 through 23550.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (23424 + i + 1) *
      refinedSplineSample (66558 - (23424 + i) + 1)) = 18836513890717006285096341109423 := by
  have hc : boundaryPieceBlock 66558 23424 127 182 335 = 18836513890717006285096341109423 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23550. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 106072891697293727863313686613953 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23551 through 23551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (23551 + i + 1) *
      refinedSplineSample (66558 - (23551 + i) + 1)) = 153614543995636635692723240501 := by
  have hc : boundaryPieceBlock 66558 23551 1 182 334 = 153614543995636635692723240501 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23551. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 106226506241289364499006409854454 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23552 through 23678.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (23552 + i + 1) *
      refinedSplineSample (66558 - (23552 + i) + 1)) = 20191761197831353908305009134008 := by
  have hc : boundaryPieceBlock 66558 23552 127 183 334 = 20191761197831353908305009134008 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23678. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 126418267439120718407311418988462 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23679 through 23679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (23679 + i + 1) *
      refinedSplineSample (66558 - (23679 + i) + 1)) = 164404646543683203835173377598 := by
  have hc : boundaryPieceBlock 66558 23679 1 183 333 = 164404646543683203835173377598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23679. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 126582672085664401611146592366060 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66558 - (22656 + i) + 1)) = 126582672085664401611146592366060 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
