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
/-- Verify the signed convolution on indices 5248 through 5374.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 193228195349921958616785285 := by
  have hc : boundaryPieceBlock 66558 5248 127 40 477 = 193228195349921958616785285 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5375 through 5375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (5375 + i + 1) *
      refinedSplineSample (66558 - (5375 + i) + 1)) = 1492651967158268369766454 := by
  have hc : boundaryPieceBlock 66558 5375 1 40 476 = 1492651967158268369766454 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5375. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 194720847317080226986551739 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5376 through 5502.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (5376 + i + 1) *
      refinedSplineSample (66558 - (5376 + i) + 1)) = 178198829376613051907135268 := by
  have hc : boundaryPieceBlock 66558 5376 127 41 476 = 178198829376613051907135268 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5502. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 372919676693693278893687007 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5503 through 5503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (5503 + i + 1) *
      refinedSplineSample (66558 - (5503 + i) + 1)) = 1286720933252904404787105 := by
  have hc : boundaryPieceBlock 66558 5503 1 41 475 = 1286720933252904404787105 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5503. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 374206397626946183298474112 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5504 through 5630.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (5504 + i + 1) *
      refinedSplineSample (66558 - (5504 + i) + 1)) = 142437280432671794902475532 := by
  have hc : boundaryPieceBlock 66558 5504 127 42 475 = 142437280432671794902475532 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5630. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 516643678059617978200949644 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5631 through 5631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (5631 + i + 1) *
      refinedSplineSample (66558 - (5631 + i) + 1)) = 936360303259435403360862 := by
  have hc : boundaryPieceBlock 66558 5631 1 42 474 = 936360303259435403360862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5631. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 517580038362877413604310506 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5632 through 5758.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (5632 + i + 1) *
      refinedSplineSample (66558 - (5632 + i) + 1)) = 91455831479820834710637045 := by
  have hc : boundaryPieceBlock 66558 5632 127 43 474 = 91455831479820834710637045 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5758. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 609035869842698248314947551 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5759 through 5759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (5759 + i + 1) *
      refinedSplineSample (66558 - (5759 + i) + 1)) = 492608689338529215866400 := by
  have hc : boundaryPieceBlock 66558 5759 1 43 473 = 492608689338529215866400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5759. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 609528478532036777530813951 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5760 through 5886.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (5760 + i + 1) *
      refinedSplineSample (66558 - (5760 + i) + 1)) = 31887045090082547143034402 := by
  have hc : boundaryPieceBlock 66558 5760 127 44 473 = 31887045090082547143034402 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5886. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 641415523622119324673848353 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5887 through 5887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (5887 + i + 1) *
      refinedSplineSample (66558 - (5887 + i) + 1)) = 8399707160179021937550 := by
  have hc : boundaryPieceBlock 66558 5887 1 44 472 = 8399707160179021937550 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5887. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 641423923329279503695785903 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5888 through 6014.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (5888 + i + 1) *
      refinedSplineSample (66558 - (5888 + i) + 1)) = -28488398883893586410457991 := by
  have hc : boundaryPieceBlock 66558 5888 127 45 472 = -28488398883893586410457991 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6014. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 612935524445385917285327912 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6015 through 6015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (6015 + i + 1) *
      refinedSplineSample (66558 - (6015 + i) + 1)) = -448261311635003038487322 := by
  have hc : boundaryPieceBlock 66558 6015 1 45 471 = -448261311635003038487322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6015. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 612487263133750914246840590 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6016 through 6142.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (6016 + i + 1) *
      refinedSplineSample (66558 - (6016 + i) + 1)) = -82121495305901798209875056 := by
  have hc : boundaryPieceBlock 66558 6016 127 46 471 = -82121495305901798209875056 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6142. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 530365767827849116036965534 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6143 through 6143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (6143 + i + 1) *
      refinedSplineSample (66558 - (6143 + i) + 1)) = -827744897655927596172432 := by
  have hc : boundaryPieceBlock 66558 6143 1 46 470 = -827744897655927596172432 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6143. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 529538022930193188440793102 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6144 through 6270.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (6144 + i + 1) *
      refinedSplineSample (66558 - (6144 + i) + 1)) = -122565406490581753184167524 := by
  have hc : boundaryPieceBlock 66558 6144 127 47 470 = -122565406490581753184167524 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6270. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 406972616439611435256625578 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6271 through 6271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (6271 + i + 1) *
      refinedSplineSample (66558 - (6271 + i) + 1)) = -1078545905805692360512112 := by
  have hc : boundaryPieceBlock 66558 6271 1 47 469 = -1078545905805692360512112 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6271. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 405894070533805742896113466 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66558 - (5248 + i) + 1)) = 405894070533805742896113466 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
