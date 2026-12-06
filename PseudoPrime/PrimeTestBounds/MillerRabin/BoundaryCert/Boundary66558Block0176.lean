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
/-- Verify the signed convolution on indices 11392 through 11518.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 1896774397194842993209343721 := by
  have hc : boundaryPieceBlock 66558 11392 127 88 429 = 1896774397194842993209343721 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11519 through 11519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (11519 + i + 1) *
      refinedSplineSample (66558 - (11519 + i) + 1)) = 18427568907488161027683132 := by
  have hc : boundaryPieceBlock 66558 11519 1 88 428 = 18427568907488161027683132 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11519. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 1915201966102331154237026853 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11520 through 11646.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (11520 + i + 1) *
      refinedSplineSample (66558 - (11520 + i) + 1)) = 2886182054082638871181243804 := by
  have hc : boundaryPieceBlock 66558 11520 127 89 428 = 2886182054082638871181243804 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11646. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 4801384020184970025418270657 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11647 through 11647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (11647 + i + 1) *
      refinedSplineSample (66558 - (11647 + i) + 1)) = 27387783971023070823593346 := by
  have hc : boundaryPieceBlock 66558 11647 1 89 427 = 27387783971023070823593346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11647. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 4828771804155993096241864003 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11648 through 11774.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (11648 + i + 1) *
      refinedSplineSample (66558 - (11648 + i) + 1)) = 4153133819192354887374778233 := by
  have hc : boundaryPieceBlock 66558 11648 127 90 427 = 4153133819192354887374778233 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11774. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 8981905623348347983616642236 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11775 through 11775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (11775 + i + 1) *
      refinedSplineSample (66558 - (11775 + i) + 1)) = 38301775875274859902796733 := by
  have hc : boundaryPieceBlock 66558 11775 1 90 426 = 38301775875274859902796733 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11775. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 9020207399223622843519438969 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11776 through 11902.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (11776 + i + 1) *
      refinedSplineSample (66558 - (11776 + i) + 1)) = 5637462009345455906349514215 := by
  have hc : boundaryPieceBlock 66558 11776 127 91 426 = 5637462009345455906349514215 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11902. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 14657669408569078749868953184 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11903 through 11903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (11903 + i + 1) *
      refinedSplineSample (66558 - (11903 + i) + 1)) = 50660886088284450886006755 := by
  have hc : boundaryPieceBlock 66558 11903 1 91 425 = 50660886088284450886006755 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 11903. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 14708330294657363200754959939 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11904 through 12030.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (11904 + i + 1) *
      refinedSplineSample (66558 - (11904 + i) + 1)) = 7262060521193087341817848801 := by
  have hc : boundaryPieceBlock 66558 11904 127 92 425 = 7262060521193087341817848801 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12030. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 21970390815850450542572808740 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12031 through 12031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (12031 + i + 1) *
      refinedSplineSample (66558 - (12031 + i) + 1)) = 63754370303483843348115541 := by
  have hc : boundaryPieceBlock 66558 12031 1 92 424 = 63754370303483843348115541 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12031. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 22034145186153934385920924281 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12032 through 12158.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (12032 + i + 1) *
      refinedSplineSample (66558 - (12032 + i) + 1)) = 8926664185133319297408889202 := by
  have hc : boundaryPieceBlock 66558 12032 127 93 424 = 8926664185133319297408889202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12158. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 30960809371287253683329813483 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12159 through 12159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (12159 + i + 1) *
      refinedSplineSample (66558 - (12159 + i) + 1)) = 76724897587749199886916720 := by
  have hc : boundaryPieceBlock 66558 12159 1 93 423 = 76724897587749199886916720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12159. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 31037534268875002883216730203 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12160 through 12286.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (12160 + i + 1) *
      refinedSplineSample (66558 - (12160 + i) + 1)) = 10517285267694645366399611704 := by
  have hc : boundaryPieceBlock 66558 12160 127 94 423 = 10517285267694645366399611704 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12286. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 41554819536569648249616341907 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12287 through 12287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (12287 + i + 1) *
      refinedSplineSample (66558 - (12287 + i) + 1)) = 88641226434836120960568554 := by
  have hc : boundaryPieceBlock 66558 12287 1 94 422 = 88641226434836120960568554 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12287. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 41643460763004484370576910461 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12288 through 12414.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (12288 + i + 1) *
      refinedSplineSample (66558 - (12288 + i) + 1)) = 11910750004674918434719227495 := by
  have hc : boundaryPieceBlock 66558 12288 127 95 422 = 11910750004674918434719227495 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12414. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 53554210767679402805296137956 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12415 through 12415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (12415 + i + 1) *
      refinedSplineSample (66558 - (12415 + i) + 1)) = 98501490669460017190595580 := by
  have hc : boundaryPieceBlock 66558 12415 1 95 421 = 98501490669460017190595580 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 11392 through 12415. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 53652712258348862822486733536 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 11392 through 12415.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_176 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (11392 + i + 1) *
      refinedSplineSample (66558 - (11392 + i) + 1)) = 53652712258348862822486733536 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
