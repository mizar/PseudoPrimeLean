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
/-- Verify the signed convolution on indices 53376 through 53502.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 9903618586904074678217460316 := by
  have hc : boundaryPieceBlock 66558 53376 127 416 101 = 9903618586904074678217460316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53503 through 53503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (53503 + i + 1) *
      refinedSplineSample (66558 - (53503 + i) + 1)) = 86642809326373879077666346 := by
  have hc : boundaryPieceBlock 66558 53503 1 416 100 = 86642809326373879077666346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53503. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 9990261396230448557295126662 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53504 through 53630.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (53504 + i + 1) *
      refinedSplineSample (66558 - (53504 + i) + 1)) = 11863372782020626248708694292 := by
  have hc : boundaryPieceBlock 66558 53504 127 417 100 = 11863372782020626248708694292 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53630. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 21853634178251074806003820954 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53631 through 53631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (53631 + i + 1) *
      refinedSplineSample (66558 - (53631 + i) + 1)) = 99243654073941205020766284 := by
  have hc : boundaryPieceBlock 66558 53631 1 417 99 = 99243654073941205020766284 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53631. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 21952877832325016011024587238 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53632 through 53758.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (53632 + i + 1) *
      refinedSplineSample (66558 - (53632 + i) + 1)) = 13107934654649987009423301576 := by
  have hc : boundaryPieceBlock 66558 53632 127 418 99 = 13107934654649987009423301576 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53758. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 35060812486975003020447888814 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53759 through 53759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (53759 + i + 1) *
      refinedSplineSample (66558 - (53759 + i) + 1)) = 106279207054905612842320206 := by
  have hc : boundaryPieceBlock 66558 53759 1 418 98 = 106279207054905612842320206 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53759. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 35167091694029908633290209020 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53760 through 53886.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (53760 + i + 1) *
      refinedSplineSample (66558 - (53760 + i) + 1)) = 13668576622738133618107735277 := by
  have hc : boundaryPieceBlock 66558 53760 127 419 98 = 13668576622738133618107735277 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53886. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 48835668316768042251397944297 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53887 through 53887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (53887 + i + 1) *
      refinedSplineSample (66558 - (53887 + i) + 1)) = 108145206735071322735485350 := by
  have hc : boundaryPieceBlock 66558 53887 1 419 97 = 108145206735071322735485350 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53887. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 48943813523503113574133429647 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53888 through 54014.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (53888 + i + 1) *
      refinedSplineSample (66558 - (53888 + i) + 1)) = 13600725151557758722297064781 := by
  have hc : boundaryPieceBlock 66558 53888 127 420 97 = 13600725151557758722297064781 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54014. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 62544538675060872296430494428 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54015 through 54015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (54015 + i + 1) *
      refinedSplineSample (66558 - (54015 + i) + 1)) = 105311197015519871849306197 := by
  have hc : boundaryPieceBlock 66558 54015 1 420 96 = 105311197015519871849306197 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54015. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 62649849872076392168279800625 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54016 through 54142.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (54016 + i + 1) *
      refinedSplineSample (66558 - (54016 + i) + 1)) = 12979536366576324268207977512 := by
  have hc : boundaryPieceBlock 66558 54016 127 421 96 = 12979536366576324268207977512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54142. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 75629386238652716436487778137 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54143 through 54143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (54143 + i + 1) *
      refinedSplineSample (66558 - (54143 + i) + 1)) = 98501490669460017190595580 := by
  have hc : boundaryPieceBlock 66558 54143 1 421 95 = 98501490669460017190595580 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54143. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 75727887729322176453678373717 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54144 through 54270.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (54144 + i + 1) *
      refinedSplineSample (66558 - (54144 + i) + 1)) = 11910750004674918434719227495 := by
  have hc : boundaryPieceBlock 66558 54144 127 422 95 = 11910750004674918434719227495 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54270. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 87638637733997094888397601212 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54271 through 54271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (54271 + i + 1) *
      refinedSplineSample (66558 - (54271 + i) + 1)) = 88641226434836120960568554 := by
  have hc : boundaryPieceBlock 66558 54271 1 422 94 = 88641226434836120960568554 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54271. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 87727278960431931009358169766 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54272 through 54398.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (54272 + i + 1) *
      refinedSplineSample (66558 - (54272 + i) + 1)) = 10517285267694645366399611704 := by
  have hc : boundaryPieceBlock 66558 54272 127 423 94 = 10517285267694645366399611704 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54398. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 98244564228126576375757781470 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54399 through 54399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (54399 + i + 1) *
      refinedSplineSample (66558 - (54399 + i) + 1)) = 76724897587749199886916720 := by
  have hc : boundaryPieceBlock 66558 54399 1 423 93 = 76724897587749199886916720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54399. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 98321289125714325575644698190 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66558 - (53376 + i) + 1)) = 98321289125714325575644698190 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
