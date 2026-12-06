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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59520 through 59647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = 30485144607748318646195543 := by
  have hc : boundaryPieceBlock 66559 59520 128 464 53 = 30485144607748318646195543 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59648 through 59775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (59648 + i + 1) *
      refinedSplineSample (66559 - (59648 + i) + 1)) = -37430786307751956639055718 := by
  have hc : boundaryPieceBlock 66559 59648 128 465 52 = -37430786307751956639055718 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59775. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -6945641700003637992860175 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59776 through 59903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (59776 + i + 1) *
      refinedSplineSample (66559 - (59776 + i) + 1)) = -92209086601477822365793007 := by
  have hc : boundaryPieceBlock 66559 59776 128 466 51 = -92209086601477822365793007 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59903. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -99154728301481460358653182 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59904 through 60031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (59904 + i + 1) *
      refinedSplineSample (66559 - (59904 + i) + 1)) = -130098861034745323169375642 := by
  have hc : boundaryPieceBlock 66559 59904 128 467 50 = -130098861034745323169375642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60031. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -229253589336226783528028824 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60032 through 60159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (60032 + i + 1) *
      refinedSplineSample (66559 - (60032 + i) + 1)) = -147907836658097789365671181 := by
  have hc : boundaryPieceBlock 66559 60032 128 468 49 = -147907836658097789365671181 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60159. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -377161425994324572893700005 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60160 through 60287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (60160 + i + 1) *
      refinedSplineSample (66559 - (60160 + i) + 1)) = -145855773654435002663481445 := by
  have hc : boundaryPieceBlock 66559 60160 128 469 48 = -145855773654435002663481445 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60287. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -523017199648759575557181450 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60288 through 60415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (60288 + i + 1) *
      refinedSplineSample (66559 - (60288 + i) + 1)) = -123637915236670565573385041 := by
  have hc : boundaryPieceBlock 66559 60288 128 470 47 = -123637915236670565573385041 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60415. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -646655114885430141130566491 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60416 through 60543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (60416 + i + 1) *
      refinedSplineSample (66559 - (60416 + i) + 1)) = -82945190051484121357879760 := by
  have hc : boundaryPieceBlock 66559 60416 128 471 46 = -82945190051484121357879760 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60543. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -729600304936914262488446251 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60544 through 60671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66559 - (60544 + i) + 1)) = -28935247312216633829641154 := by
  have hc : boundaryPieceBlock 66559 60544 128 472 45 = -28935247312216633829641154 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60671. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -758535552249130896318087405 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60672 through 60799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (60672 + i + 1) *
      refinedSplineSample (66559 - (60672 + i) + 1)) = 31893887452402175012269424 := by
  have hc : boundaryPieceBlock 66559 60672 128 473 44 = 31893887452402175012269424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60799. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -726641664796728721305817981 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60800 through 60927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (60800 + i + 1) *
      refinedSplineSample (66559 - (60800 + i) + 1)) = 91943950654881956349994041 := by
  have hc : boundaryPieceBlock 66559 60800 128 474 43 = 91943950654881956349994041 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60927. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -634697714141846764955823940 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60928 through 61055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (60928 + i + 1) *
      refinedSplineSample (66559 - (60928 + i) + 1)) = 143366640327984606638703316 := by
  have hc : boundaryPieceBlock 66559 60928 128 475 42 = 143366640327984606638703316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 61055. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -491331073813862158317120624 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61056 through 61183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (61056 + i + 1) *
      refinedSplineSample (66559 - (61056 + i) + 1)) = 179476786698467351498712551 := by
  have hc : boundaryPieceBlock 66559 61056 128 476 41 = 179476786698467351498712551 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 61183. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -311854287115394806818408073 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61184 through 61311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (61184 + i + 1) *
      refinedSplineSample (66559 - (61184 + i) + 1)) = 194711339813498491180027180 := by
  have hc : boundaryPieceBlock 66559 61184 128 477 40 = 194711339813498491180027180 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 61311. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = -117142947301896315638380893 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61312 through 61439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (61312 + i + 1) *
      refinedSplineSample (66559 - (61312 + i) + 1)) = 189213486054267669184160060 := by
  have hc : boundaryPieceBlock 66559 61312 128 478 39 = 189213486054267669184160060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 61439. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = 72070538752371353545779167 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61440 through 61567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (61440 + i + 1) *
      refinedSplineSample (66559 - (61440 + i) + 1)) = 166317322579216630844222626 := by
  have hc : boundaryPieceBlock 66559 61440 128 479 38 = 166317322579216630844222626 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 61567. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = 238387861331587984390001793 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 59520 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_464 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66559 - (59520 + i) + 1)) = 238387861331587984390001793 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
