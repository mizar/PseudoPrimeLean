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

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8320 through 8444.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = 166812183212289721804221357 := by
  have hc : boundaryPieceBlock 66556 8320 125 64 453 = 166812183212289721804221357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8445 through 8447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (8445 + i + 1) *
      refinedSplineSample (66556 - (8445 + i) + 1)) = 526097981396807407641566 := by
  have hc : boundaryPieceBlock 66556 8445 3 64 452 = 526097981396807407641566 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8447. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = 167338281193686529211862923 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8448 through 8572.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (8448 + i + 1) *
      refinedSplineSample (66556 - (8448 + i) + 1)) = -57320574918501509539160952 := by
  have hc : boundaryPieceBlock 66556 8448 125 65 452 = -57320574918501509539160952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8572. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = 110017706275185019672701971 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8573 through 8575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (8573 + i + 1) *
      refinedSplineSample (66556 - (8573 + i) + 1)) = -2606965981010129971839029 := by
  have hc : boundaryPieceBlock 66556 8573 3 65 451 = -2606965981010129971839029 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8575. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = 107410740294174889700862942 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8576 through 8700.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (8576 + i + 1) *
      refinedSplineSample (66556 - (8576 + i) + 1)) = -99016769190795425099790573 := by
  have hc : boundaryPieceBlock 66556 8576 125 66 451 = -99016769190795425099790573 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8700. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = 8393971103379464601072369 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8701 through 8703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (8701 + i + 1) *
      refinedSplineSample (66556 - (8701 + i) + 1)) = -1995900789690413496518043 := by
  have hc : boundaryPieceBlock 66556 8701 3 66 450 = -1995900789690413496518043 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8703. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = 6398070313689051104554326 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8704 through 8828.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (8704 + i + 1) *
      refinedSplineSample (66556 - (8704 + i) + 1)) = -111006503010785117176955842 := by
  have hc : boundaryPieceBlock 66556 8704 125 67 450 = -111006503010785117176955842 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8828. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -104608432697096066072401516 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8829 through 8831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (8829 + i + 1) *
      refinedSplineSample (66556 - (8829 + i) + 1)) = -3603638686694440278797409 := by
  have hc : boundaryPieceBlock 66556 8829 3 67 449 = -3603638686694440278797409 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8831. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -108212071383790506351198925 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8832 through 8956.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (8832 + i + 1) *
      refinedSplineSample (66556 - (8832 + i) + 1)) = -207596527901382732837975043 := by
  have hc : boundaryPieceBlock 66556 8832 125 68 449 = -207596527901382732837975043 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8956. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -315808599285173239189173968 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8957 through 8959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (8957 + i + 1) *
      refinedSplineSample (66556 - (8957 + i) + 1)) = -5946183418792521646984119 := by
  have hc : boundaryPieceBlock 66556 8957 3 68 448 = -5946183418792521646984119 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8959. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -321754782703965760836158087 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8960 through 9084.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (8960 + i + 1) *
      refinedSplineSample (66556 - (8960 + i) + 1)) = -189555381519793457791822962 := by
  have hc : boundaryPieceBlock 66556 8960 125 69 448 = -189555381519793457791822962 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9084. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -511310164223759218627981049 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9085 through 9087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (9085 + i + 1) *
      refinedSplineSample (66556 - (9085 + i) + 1)) = -2464256255649071327772594 := by
  have hc : boundaryPieceBlock 66556 9085 3 69 447 = -2464256255649071327772594 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9087. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -513774420479408289955753643 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9088 through 9212.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (9088 + i + 1) *
      refinedSplineSample (66556 - (9088 + i) + 1)) = 270613571674562973436027 := by
  have hc : boundaryPieceBlock 66556 9088 125 70 447 = 270613571674562973436027 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9212. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -513503806907733726982317616 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9213 through 9215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (9213 + i + 1) *
      refinedSplineSample (66556 - (9213 + i) + 1)) = 2888554220955954625909907 := by
  have hc : boundaryPieceBlock 66556 9213 3 70 446 = 2888554220955954625909907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9215. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -510615252686777772356407709 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9216 through 9340.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (9216 + i + 1) *
      refinedSplineSample (66556 - (9216 + i) + 1)) = 288787401060313972092025605 := by
  have hc : boundaryPieceBlock 66556 9216 125 71 446 = 288787401060313972092025605 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9340. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -221827851626463800264382104 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9341 through 9343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (9341 + i + 1) *
      refinedSplineSample (66556 - (9341 + i) + 1)) = 11393418233120564612123142 := by
  have hc : boundaryPieceBlock 66556 9341 3 71 445 = 11393418233120564612123142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9343. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -210434433393343235652258962 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 8320 through 9343.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_128 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66556 - (8320 + i) + 1)) = -210434433393343235652258962 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
