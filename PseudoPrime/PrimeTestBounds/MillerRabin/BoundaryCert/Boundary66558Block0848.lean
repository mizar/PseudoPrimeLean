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
/-- Verify the signed convolution on indices 54400 through 54526.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 8926664185133319297408889202 := by
  have hc : boundaryPieceBlock 66558 54400 127 424 93 = 8926664185133319297408889202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54527 through 54527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (54527 + i + 1) *
      refinedSplineSample (66558 - (54527 + i) + 1)) = 63754370303483843348115541 := by
  have hc : boundaryPieceBlock 66558 54527 1 424 92 = 63754370303483843348115541 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54527. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 8990418555436803140757004743 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54528 through 54654.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (54528 + i + 1) *
      refinedSplineSample (66558 - (54528 + i) + 1)) = 7262060521193087341817848801 := by
  have hc : boundaryPieceBlock 66558 54528 127 425 92 = 7262060521193087341817848801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54654. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 16252479076629890482574853544 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54655 through 54655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (54655 + i + 1) *
      refinedSplineSample (66558 - (54655 + i) + 1)) = 50660886088284450886006755 := by
  have hc : boundaryPieceBlock 66558 54655 1 425 91 = 50660886088284450886006755 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54655. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 16303139962718174933460860299 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54656 through 54782.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (54656 + i + 1) *
      refinedSplineSample (66558 - (54656 + i) + 1)) = 5637462009345455906349514215 := by
  have hc : boundaryPieceBlock 66558 54656 127 426 91 = 5637462009345455906349514215 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54782. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 21940601972063630839810374514 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54783 through 54783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (54783 + i + 1) *
      refinedSplineSample (66558 - (54783 + i) + 1)) = 38301775875274859902796733 := by
  have hc : boundaryPieceBlock 66558 54783 1 426 90 = 38301775875274859902796733 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54783. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 21978903747938905699713171247 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54784 through 54910.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (54784 + i + 1) *
      refinedSplineSample (66558 - (54784 + i) + 1)) = 4153133819192354887374778233 := by
  have hc : boundaryPieceBlock 66558 54784 127 427 90 = 4153133819192354887374778233 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54910. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 26132037567131260587087949480 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54911 through 54911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (54911 + i + 1) *
      refinedSplineSample (66558 - (54911 + i) + 1)) = 27387783971023070823593346 := by
  have hc : boundaryPieceBlock 66558 54911 1 427 89 = 27387783971023070823593346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54911. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 26159425351102283657911542826 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54912 through 55038.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (54912 + i + 1) *
      refinedSplineSample (66558 - (54912 + i) + 1)) = 2886182054082638871181243804 := by
  have hc : boundaryPieceBlock 66558 54912 127 428 89 = 2886182054082638871181243804 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55038. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 29045607405184922529092786630 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55039 through 55039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (55039 + i + 1) *
      refinedSplineSample (66558 - (55039 + i) + 1)) = 18427568907488161027683132 := by
  have hc : boundaryPieceBlock 66558 55039 1 428 88 = 18427568907488161027683132 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55039. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 29064034974092410690120469762 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55040 through 55166.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (55040 + i + 1) *
      refinedSplineSample (66558 - (55040 + i) + 1)) = 1896774397194842993209343721 := by
  have hc : boundaryPieceBlock 66558 55040 127 429 88 = 1896774397194842993209343721 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55166. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 30960809371287253683329813483 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55167 through 55167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (55167 + i + 1) *
      refinedSplineSample (66558 - (55167 + i) + 1)) = 11835359436189631565380680 := by
  have hc : boundaryPieceBlock 66558 55167 1 429 87 = 11835359436189631565380680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55167. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 30972644730723443314895194163 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55168 through 55294.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (55168 + i + 1) *
      refinedSplineSample (66558 - (55168 + i) + 1)) = 1207317745576185134437260900 := by
  have hc : boundaryPieceBlock 66558 55168 127 430 87 = 1207317745576185134437260900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55294. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32179962476299628449332455063 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55295 through 55295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (55295 + i + 1) *
      refinedSplineSample (66558 - (55295 + i) + 1)) = 7547869272085308978699400 := by
  have hc : boundaryPieceBlock 66558 55295 1 430 86 = 7547869272085308978699400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55295. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32187510345571713758311154463 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55296 through 55422.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (55296 + i + 1) *
      refinedSplineSample (66558 - (55296 + i) + 1)) = 798708419609744452648700850 := by
  have hc : boundaryPieceBlock 66558 55296 127 431 86 = 798708419609744452648700850 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55422. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32986218765181458210959855313 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55423 through 55423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (55423 + i + 1) *
      refinedSplineSample (66558 - (55423 + i) + 1)) = 5367327900335041493202954 := by
  have hc : boundaryPieceBlock 66558 55423 1 431 85 = 5367327900335041493202954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55423. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32991586093081793252453058267 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66558 - (54400 + i) + 1)) = 32991586093081793252453058267 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
