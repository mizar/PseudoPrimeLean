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
/-- Verify the signed convolution on indices 15488 through 15614.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 131752743447097651702880400832 := by
  have hc : boundaryPieceBlock 66558 15488 127 120 397 = 131752743447097651702880400832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15615 through 15615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (15615 + i + 1) *
      refinedSplineSample (66558 - (15615 + i) + 1)) = 1126386551683679857641013440 := by
  have hc : boundaryPieceBlock 66558 15615 1 120 396 = 1126386551683679857641013440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15615. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 132879129998781331560521414272 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15616 through 15742.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (15616 + i + 1) *
      refinedSplineSample (66558 - (15616 + i) + 1)) = 154145213047372902362969978561 := by
  have hc : boundaryPieceBlock 66558 15616 127 121 396 = 154145213047372902362969978561 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15742. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 287024343046154233923491392833 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15743 through 15743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (15743 + i + 1) *
      refinedSplineSample (66558 - (15743 + i) + 1)) = 1299645209424611041195067172 := by
  have hc : boundaryPieceBlock 66558 15743 1 121 395 = 1299645209424611041195067172 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15743. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 288323988255578844964686460005 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15744 through 15870.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (15744 + i + 1) *
      refinedSplineSample (66558 - (15744 + i) + 1)) = 175441578902031102911576506738 := by
  have hc : boundaryPieceBlock 66558 15744 127 122 395 = 175441578902031102911576506738 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15870. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 463765567157609947876262966743 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15871 through 15871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (15871 + i + 1) *
      refinedSplineSample (66558 - (15871 + i) + 1)) = 1460460480411092350809738852 := by
  have hc : boundaryPieceBlock 66558 15871 1 122 394 = 1460460480411092350809738852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15871. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 465226027638021040227072705595 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15872 through 15998.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (15872 + i + 1) *
      refinedSplineSample (66558 - (15872 + i) + 1)) = 194654989719943166539102907477 := by
  have hc : boundaryPieceBlock 66558 15872 127 123 394 = 194654989719943166539102907477 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15998. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 659881017357964206766175613072 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15999 through 15999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (15999 + i + 1) *
      refinedSplineSample (66558 - (15999 + i) + 1)) = 1600856499020712374134535184 := by
  have hc : boundaryPieceBlock 66558 15999 1 123 393 = 1600856499020712374134535184 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15999. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 661481873856984919140310148256 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16000 through 16126.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (16000 + i + 1) *
      refinedSplineSample (66558 - (16000 + i) + 1)) = 210752410433381849532355474254 := by
  have hc : boundaryPieceBlock 66558 16000 127 124 393 = 210752410433381849532355474254 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16126. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 872234284290366768672665622510 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16127 through 16127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (16127 + i + 1) *
      refinedSplineSample (66558 - (16127 + i) + 1)) = 1712589988553347584377638323 := by
  have hc : boundaryPieceBlock 66558 16127 1 124 392 = 1712589988553347584377638323 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16127. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 873946874278920116257043260833 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16128 through 16254.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (16128 + i + 1) *
      refinedSplineSample (66558 - (16128 + i) + 1)) = 222693579457527236934916116949 := by
  have hc : boundaryPieceBlock 66558 16128 127 125 392 = 222693579457527236934916116949 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16254. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1096640453736447353191959377782 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16255 through 16255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (16255 + i + 1) *
      refinedSplineSample (66558 - (16255 + i) + 1)) = 1787559625722093253132780338 := by
  have hc : boundaryPieceBlock 66558 16255 1 125 391 = 1787559625722093253132780338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16255. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1098428013362169446445092158120 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16256 through 16382.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (16256 + i + 1) *
      refinedSplineSample (66558 - (16256 + i) + 1)) = 229458623214940420162069761103 := by
  have hc : boundaryPieceBlock 66558 16256 127 126 391 = 229458623214940420162069761103 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16382. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1327886636577109866607161919223 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16383 through 16383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (16383 + i + 1) *
      refinedSplineSample (66558 - (16383 + i) + 1)) = 1817832328485332746768061477 := by
  have hc : boundaryPieceBlock 66558 16383 1 126 390 = 1817832328485332746768061477 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16383. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1329704468905595199353929980700 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16384 through 16510.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (16384 + i + 1) *
      refinedSplineSample (66558 - (16384 + i) + 1)) = 230066099797475442033810243977 := by
  have hc : boundaryPieceBlock 66558 16384 127 127 390 = 230066099797475442033810243977 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16510. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1559770568703070641387740224677 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16511 through 16511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (16511 + i + 1) *
      refinedSplineSample (66558 - (16511 + i) + 1)) = 1795943202602780336155000104 := by
  have hc : boundaryPieceBlock 66558 16511 1 127 389 = 1795943202602780336155000104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16511. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1561566511905673421723895224781 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66558 - (15488 + i) + 1)) = 1561566511905673421723895224781 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
