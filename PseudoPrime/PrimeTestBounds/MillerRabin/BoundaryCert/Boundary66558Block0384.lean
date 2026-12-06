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
/-- Verify the signed convolution on indices 24704 through 24830.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 33351724651801630840190367663631 := by
  have hc : boundaryPieceBlock 66558 24704 127 192 325 = 33351724651801630840190367663631 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24831 through 24831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (24831 + i + 1) *
      refinedSplineSample (66558 - (24831 + i) + 1)) = 268574712052560446925467943952 := by
  have hc : boundaryPieceBlock 66558 24831 1 192 324 = 268574712052560446925467943952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24831. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 33620299363854191287115835607583 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24832 through 24958.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (24832 + i + 1) *
      refinedSplineSample (66558 - (24832 + i) + 1)) = 34866782702260947924513024257178 := by
  have hc : boundaryPieceBlock 66558 24832 127 193 324 = 34866782702260947924513024257178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24958. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 68487082066115139211628859864761 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24959 through 24959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (24959 + i + 1) *
      refinedSplineSample (66558 - (24959 + i) + 1)) = 280508950809784879652755219485 := by
  have hc : boundaryPieceBlock 66558 24959 1 193 323 = 280508950809784879652755219485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 24959. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 68767591016924924091281615084246 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 24960 through 25086.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (24960 + i + 1) *
      refinedSplineSample (66558 - (24960 + i) + 1)) = 36382180090212432680618755913398 := by
  have hc : boundaryPieceBlock 66558 24960 127 194 323 = 36382180090212432680618755913398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25086. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 105149771107137356771900370997644 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25087 through 25087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (25087 + i + 1) *
      refinedSplineSample (66558 - (25087 + i) + 1)) = 292436018734467027384782610240 := by
  have hc : boundaryPieceBlock 66558 25087 1 194 322 = 292436018734467027384782610240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25087. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 105442207125871823799285153607884 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25088 through 25214.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (25088 + i + 1) *
      refinedSplineSample (66558 - (25088 + i) + 1)) = 37895480887139385585820178473347 := by
  have hc : boundaryPieceBlock 66558 25088 127 195 322 = 37895480887139385585820178473347 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25214. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 143337688013011209385105332081231 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25215 through 25215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (25215 + i + 1) *
      refinedSplineSample (66558 - (25215 + i) + 1)) = 304337500032362941993079017734 := by
  have hc : boundaryPieceBlock 66558 25215 1 195 321 = 304337500032362941993079017734 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25215. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 143642025513043572327098411098965 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25216 through 25342.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (25216 + i + 1) *
      refinedSplineSample (66558 - (25216 + i) + 1)) = 39404449041325551490874464865339 := by
  have hc : boundaryPieceBlock 66558 25216 127 196 321 = 39404449041325551490874464865339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25342. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 183046474554369123817972875964304 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25343 through 25343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (25343 + i + 1) *
      refinedSplineSample (66558 - (25343 + i) + 1)) = 316196588693788888025327469280 := by
  have hc : boundaryPieceBlock 66558 25343 1 196 320 = 316196588693788888025327469280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25343. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 183362671143062912705998203433584 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25344 through 25470.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (25344 + i + 1) *
      refinedSplineSample (66558 - (25344 + i) + 1)) = 40907038016371749231296617868645 := by
  have hc : boundaryPieceBlock 66558 25344 127 197 320 = 40907038016371749231296617868645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25470. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 224269709159434661937294821302229 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25471 through 25471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (25471 + i + 1) *
      refinedSplineSample (66558 - (25471 + i) + 1)) = 327997855459535163523179317157 := by
  have hc : boundaryPieceBlock 66558 25471 1 197 319 = 327997855459535163523179317157 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25471. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 224597707014894197100818000619386 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25472 through 25598.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (25472 + i + 1) *
      refinedSplineSample (66558 - (25472 + i) + 1)) = 42401387338474627726926309550615 := by
  have hc : boundaryPieceBlock 66558 25472 127 198 319 = 42401387338474627726926309550615 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25598. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 266999094353368824827744310170001 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25599 through 25599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (25599 + i + 1) *
      refinedSplineSample (66558 - (25599 + i) + 1)) = 339727415866808660757641698596 := by
  have hc : boundaryPieceBlock 66558 25599 1 198 318 = 339727415866808660757641698596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25599. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 267338821769235633488501951868597 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25600 through 25726.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (25600 + i + 1) *
      refinedSplineSample (66558 - (25600 + i) + 1)) = 43885814202893799200427175949490 := by
  have hc : boundaryPieceBlock 66558 25600 127 199 318 = 43885814202893799200427175949490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25726. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 311224635972129432688929127818087 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25727 through 25727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (25727 + i + 1) *
      refinedSplineSample (66558 - (25727 + i) + 1)) = 351372571679963449815450088500 := by
  have hc : boundaryPieceBlock 66558 25727 1 199 317 = 351372571679963449815450088500 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 24704 through 25727. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 311576008543809396138744577906587 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 24704 through 25727.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_384 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (24704 + i + 1) *
      refinedSplineSample (66558 - (24704 + i) + 1)) = 311576008543809396138744577906587 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
