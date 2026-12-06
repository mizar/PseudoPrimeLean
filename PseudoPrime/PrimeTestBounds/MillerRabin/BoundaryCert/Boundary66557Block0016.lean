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
/-- Verify the signed convolution on indices 1152 through 1277.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -59917178822818910850557504 := by
  have hc : boundaryPieceBlock 66557 1152 126 8 509 = -59917178822818910850557504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1278 through 1279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (1278 + i + 1) *
      refinedSplineSample (66557 - (1278 + i) + 1)) = -1140022847150195729423608 := by
  have hc : boundaryPieceBlock 66557 1278 2 8 508 = -1140022847150195729423608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1279. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -61057201669969106579981112 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1280 through 1405.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (1280 + i + 1) *
      refinedSplineSample (66557 - (1280 + i) + 1)) = -78324210828784408386062327 := by
  have hc : boundaryPieceBlock 66557 1280 126 9 508 = -78324210828784408386062327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1405. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -139381412498753514966043439 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1406 through 1407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (1406 + i + 1) *
      refinedSplineSample (66557 - (1406 + i) + 1)) = -1304936387497945120929814 := by
  have hc : boundaryPieceBlock 66557 1406 2 9 507 = -1304936387497945120929814 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1407. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -140686348886251460086973253 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1408 through 1533.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (1408 + i + 1) *
      refinedSplineSample (66557 - (1408 + i) + 1)) = -80884960681919884017219990 := by
  have hc : boundaryPieceBlock 66557 1408 126 10 507 = -80884960681919884017219990 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1533. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -221571309568171344104193243 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1534 through 1535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (1534 + i + 1) *
      refinedSplineSample (66557 - (1534 + i) + 1)) = -1231291262094628358142377 := by
  have hc : boundaryPieceBlock 66557 1534 2 10 506 = -1231291262094628358142377 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1535. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -222802600830265972462335620 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1536 through 1661.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (1536 + i + 1) *
      refinedSplineSample (66557 - (1536 + i) + 1)) = -71705489237312224976627387 := by
  have hc : boundaryPieceBlock 66557 1536 126 11 506 = -71705489237312224976627387 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1661. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -294508090067578197438963007 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1662 through 1663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (1662 + i + 1) *
      refinedSplineSample (66557 - (1662 + i) + 1)) = -1026335262374849601818916 := by
  have hc : boundaryPieceBlock 66557 1662 2 11 505 = -1026335262374849601818916 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1663. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -295534425329953047040781923 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1664 through 1789.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (1664 + i + 1) *
      refinedSplineSample (66557 - (1664 + i) + 1)) = -55795405547537965958464759 := by
  have hc : boundaryPieceBlock 66557 1664 126 12 505 = -55795405547537965958464759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1789. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -351329830877491012999246682 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1790 through 1791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (1790 + i + 1) *
      refinedSplineSample (66557 - (1790 + i) + 1)) = -730273759536137412562368 := by
  have hc : boundaryPieceBlock 66557 1790 2 12 504 = -730273759536137412562368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1791. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -352060104637027150411809050 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1792 through 1917.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (1792 + i + 1) *
      refinedSplineSample (66557 - (1792 + i) + 1)) = -34216223908938987786383439 := by
  have hc : boundaryPieceBlock 66557 1792 126 13 504 = -34216223908938987786383439 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1917. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -386276328545966138198192489 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1918 through 1919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (1918 + i + 1) *
      refinedSplineSample (66557 - (1918 + i) + 1)) = -351231805772861247129396 := by
  have hc : boundaryPieceBlock 66557 1918 2 13 503 = -351231805772861247129396 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1919. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -386627560351738999445321885 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1920 through 2045.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (1920 + i + 1) *
      refinedSplineSample (66557 - (1920 + i) + 1)) = -10998553387651419254682765 := by
  have hc : boundaryPieceBlock 66557 1920 126 14 503 = -10998553387651419254682765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2045. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -397626113739390418700004650 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2046 through 2047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (2046 + i + 1) *
      refinedSplineSample (66557 - (2046 + i) + 1)) = -2774186809506603827807 := by
  have hc : boundaryPieceBlock 66557 2046 2 14 502 = -2774186809506603827807 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2047. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -397628887926199925303832457 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2048 through 2173.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (2048 + i + 1) *
      refinedSplineSample (66557 - (2048 + i) + 1)) = 10270362803032450921203227 := by
  have hc : boundaryPieceBlock 66557 2048 126 15 502 = 10270362803032450921203227 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2173. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -387358525123167474382629230 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2174 through 2175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (2174 + i + 1) *
      refinedSplineSample (66557 - (2174 + i) + 1)) = 321708217539221944374055 := by
  have hc : boundaryPieceBlock 66557 2174 2 15 501 = 321708217539221944374055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2175. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -387036816905628252438255175 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66557 - (1152 + i) + 1)) = -387036816905628252438255175 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
