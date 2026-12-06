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
/-- Verify the signed convolution on indices 59520 through 59646.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = 29954511295274375170495328 := by
  have hc : boundaryPieceBlock 66558 59520 127 464 53 = 29954511295274375170495328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59647 through 59647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (59647 + i + 1) *
      refinedSplineSample (66558 - (59647 + i) + 1)) = -46441876670382476853552 := by
  have hc : boundaryPieceBlock 66558 59647 1 464 52 = -46441876670382476853552 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59647. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = 29908069418603992693641776 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59648 through 59774.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (59648 + i + 1) *
      refinedSplineSample (66558 - (59648 + i) + 1)) = -37386172153830158716275250 := by
  have hc : boundaryPieceBlock 66558 59648 127 465 52 = -37386172153830158716275250 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59774. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -7478102735226166022633474 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59775 through 59775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (59775 + i + 1) *
      refinedSplineSample (66558 - (59775 + i) + 1)) = -524983549644354935873984 := by
  have hc : boundaryPieceBlock 66558 59775 1 465 51 = -524983549644354935873984 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59775. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -8003086284870520958507458 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59776 through 59902.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (59776 + i + 1) *
      refinedSplineSample (66558 - (59776 + i) + 1)) = -91688605569195732876956719 := by
  have hc : boundaryPieceBlock 66558 59776 127 466 51 = -91688605569195732876956719 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59902. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -99691691854066253835464177 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59903 through 59903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (59903 + i + 1) *
      refinedSplineSample (66558 - (59903 + i) + 1)) = -896735169754903510021992 := by
  have hc : boundaryPieceBlock 66558 59903 1 466 50 = -896735169754903510021992 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 59903. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -100588427023821157345486169 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59904 through 60030.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (59904 + i + 1) *
      refinedSplineSample (66558 - (59904 + i) + 1)) = -129208478521318370191753274 := by
  have hc : boundaryPieceBlock 66558 59904 127 467 50 = -129208478521318370191753274 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60030. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -229796905545139527537239443 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60031 through 60031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (60031 + i + 1) *
      refinedSplineSample (66558 - (60031 + i) + 1)) = -1112019735321419782464980 := by
  have hc : boundaryPieceBlock 66558 60031 1 467 49 = -1112019735321419782464980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60031. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -230908925280460947319704423 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60032 through 60158.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (60032 + i + 1) *
      refinedSplineSample (66558 - (60032 + i) + 1)) = -146803039179986197839144030 := by
  have hc : boundaryPieceBlock 66558 60032 127 468 49 = -146803039179986197839144030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60158. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -377711964460447145158848453 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60159 through 60159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (60159 + i + 1) *
      refinedSplineSample (66558 - (60159 + i) + 1)) = -1173755716052123012061694 := by
  have hc : boundaryPieceBlock 66558 60159 1 468 48 = -1173755716052123012061694 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60159. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -378885720176499268170910147 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60160 through 60286.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (60160 + i + 1) *
      refinedSplineSample (66558 - (60160 + i) + 1)) = -144689139989704940901505084 := by
  have hc : boundaryPieceBlock 66558 60160 127 469 48 = -144689139989704940901505084 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60286. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -523574860166204209072415231 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60287 through 60287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (60287 + i + 1) *
      refinedSplineSample (66558 - (60287 + i) + 1)) = -1078545905805692360512112 := by
  have hc : boundaryPieceBlock 66558 60287 1 469 47 = -1078545905805692360512112 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60287. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -524653406072009901432927343 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60288 through 60414.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (60288 + i + 1) *
      refinedSplineSample (66558 - (60288 + i) + 1)) = -122565406490581753184167524 := by
  have hc : boundaryPieceBlock 66558 60288 127 470 47 = -122565406490581753184167524 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60414. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -647218812562591654617094867 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60415 through 60415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (60415 + i + 1) *
      refinedSplineSample (66558 - (60415 + i) + 1)) = -827744897655927596172432 := by
  have hc : boundaryPieceBlock 66558 60415 1 470 46 = -827744897655927596172432 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60415. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -648046557460247582213267299 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60416 through 60542.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (60416 + i + 1) *
      refinedSplineSample (66558 - (60416 + i) + 1)) = -82121495305901798209875056 := by
  have hc : boundaryPieceBlock 66558 60416 127 471 46 = -82121495305901798209875056 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60542. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -730168052766149380423142355 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60543 through 60543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (60543 + i + 1) *
      refinedSplineSample (66558 - (60543 + i) + 1)) = -448261311635003038487322 := by
  have hc : boundaryPieceBlock 66558 60543 1 471 45 = -448261311635003038487322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 59520 through 60543. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -730616314077784383461629677 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 59520 through 60543.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_928 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (59520 + i + 1) *
      refinedSplineSample (66558 - (59520 + i) + 1)) = -730616314077784383461629677 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
