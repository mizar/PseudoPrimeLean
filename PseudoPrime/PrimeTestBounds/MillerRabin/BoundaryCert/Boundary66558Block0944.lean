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
/-- Verify the signed convolution on indices 60544 through 60670.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = -28488398883893586410457991 := by
  have hc : boundaryPieceBlock 66558 60544 127 472 45 = -28488398883893586410457991 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60671 through 60671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (60671 + i + 1) *
      refinedSplineSample (66558 - (60671 + i) + 1)) = 8399707160179021937550 := by
  have hc : boundaryPieceBlock 66558 60671 1 472 44 = 8399707160179021937550 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60671. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = -28479999176733407388520441 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60672 through 60798.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (60672 + i + 1) *
      refinedSplineSample (66558 - (60672 + i) + 1)) = 31887045090082547143034402 := by
  have hc : boundaryPieceBlock 66558 60672 127 473 44 = 31887045090082547143034402 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60798. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 3407045913349139754513961 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60799 through 60799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (60799 + i + 1) *
      refinedSplineSample (66558 - (60799 + i) + 1)) = 492608689338529215866400 := by
  have hc : boundaryPieceBlock 66558 60799 1 473 43 = 492608689338529215866400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60799. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 3899654602687668970380361 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60800 through 60926.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (60800 + i + 1) *
      refinedSplineSample (66558 - (60800 + i) + 1)) = 91455831479820834710637045 := by
  have hc : boundaryPieceBlock 66558 60800 127 474 43 = 91455831479820834710637045 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60926. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 95355486082508503681017406 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60927 through 60927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (60927 + i + 1) *
      refinedSplineSample (66558 - (60927 + i) + 1)) = 936360303259435403360862 := by
  have hc : boundaryPieceBlock 66558 60927 1 474 42 = 936360303259435403360862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60927. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 96291846385767939084378268 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60928 through 61054.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (60928 + i + 1) *
      refinedSplineSample (66558 - (60928 + i) + 1)) = 142437280432671794902475532 := by
  have hc : boundaryPieceBlock 66558 60928 127 475 42 = 142437280432671794902475532 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61054. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 238729126818439733986853800 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61055 through 61055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (61055 + i + 1) *
      refinedSplineSample (66558 - (61055 + i) + 1)) = 1286720933252904404787105 := by
  have hc : boundaryPieceBlock 66558 61055 1 475 41 = 1286720933252904404787105 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61055. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 240015847751692638391640905 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61056 through 61182.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (61056 + i + 1) *
      refinedSplineSample (66558 - (61056 + i) + 1)) = 178198829376613051907135268 := by
  have hc : boundaryPieceBlock 66558 61056 127 476 41 = 178198829376613051907135268 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61182. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 418214677128305690298776173 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61183 through 61183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (61183 + i + 1) *
      refinedSplineSample (66558 - (61183 + i) + 1)) = 1492651967158268369766454 := by
  have hc : boundaryPieceBlock 66558 61183 1 476 40 = 1492651967158268369766454 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61183. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 419707329095463958668542627 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61184 through 61310.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (61184 + i + 1) *
      refinedSplineSample (66558 - (61184 + i) + 1)) = 193228195349921958616785285 := by
  have hc : boundaryPieceBlock 66558 61184 127 477 40 = 193228195349921958616785285 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61310. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 612935524445385917285327912 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61311 through 61311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (61311 + i + 1) *
      refinedSplineSample (66558 - (61311 + i) + 1)) = 1523494524025567113839424 := by
  have hc : boundaryPieceBlock 66558 61311 1 477 39 = 1523494524025567113839424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61311. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 614459018969411484399167336 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61312 through 61438.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (61312 + i + 1) *
      refinedSplineSample (66558 - (61312 + i) + 1)) = 187699230602308330812130733 := by
  have hc : boundaryPieceBlock 66558 61312 127 478 39 = 187699230602308330812130733 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61438. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 802158249571719815211298069 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61439 through 61439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (61439 + i + 1) *
      refinedSplineSample (66558 - (61439 + i) + 1)) = 1409645049261804033266844 := by
  have hc : boundaryPieceBlock 66558 61439 1 478 38 = 1409645049261804033266844 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61439. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 803567894620981619244564913 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61440 through 61566.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (61440 + i + 1) *
      refinedSplineSample (66558 - (61440 + i) + 1)) = 164915798631257170645272036 := by
  have hc : boundaryPieceBlock 66558 61440 127 479 38 = 164915798631257170645272036 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61566. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 968483693252238789889836949 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61567 through 61567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (61567 + i + 1) *
      refinedSplineSample (66558 - (61567 + i) + 1)) = 1169646410123476517389357 := by
  have hc : boundaryPieceBlock 66558 61567 1 479 37 = 1169646410123476517389357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61567. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 969653339662362266407226306 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66558 - (60544 + i) + 1)) = 969653339662362266407226306 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
