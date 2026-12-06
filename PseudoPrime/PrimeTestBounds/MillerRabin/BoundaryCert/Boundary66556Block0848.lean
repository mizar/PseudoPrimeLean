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
/-- Verify the signed convolution on indices 54400 through 54524.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 8774366291308721690302446089 := by
  have hc : boundaryPieceBlock 66556 54400 125 424 93 = 8774366291308721690302446089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54525 through 54527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (54525 + i + 1) *
      refinedSplineSample (66556 - (54525 + i) + 1)) = 190972903390352043817658654 := by
  have hc : boundaryPieceBlock 66556 54525 3 424 92 = 190972903390352043817658654 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54527. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 8965339194699073734120104743 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54528 through 54652.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (54528 + i + 1) *
      refinedSplineSample (66556 - (54528 + i) + 1)) = 7135557148458082983976588571 := by
  have hc : boundaryPieceBlock 66556 54528 125 425 92 = 7135557148458082983976588571 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54652. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 16100896343157156718096693314 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54653 through 54655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (54653 + i + 1) *
      refinedSplineSample (66556 - (54653 + i) + 1)) = 151696492653246851985864104 := by
  have hc : boundaryPieceBlock 66556 54653 3 425 91 = 151696492653246851985864104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54655. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 16252592835810403570082557418 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54656 through 54780.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (54656 + i + 1) *
      refinedSplineSample (66556 - (54656 + i) + 1)) = 5536981736173607421802654323 := by
  have hc : boundaryPieceBlock 66556 54656 125 426 91 = 5536981736173607421802654323 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54780. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 21789574571984010991885211741 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54781 through 54783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (54781 + i + 1) *
      refinedSplineSample (66556 - (54781 + i) + 1)) = 114641997761469313225289482 := by
  have hc : boundaryPieceBlock 66556 54781 3 426 90 = 114641997761469313225289482 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54783. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 21904216569745480305110501223 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54784 through 54908.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (54784 + i + 1) *
      refinedSplineSample (66556 - (54784 + i) + 1)) = 4077202841599181748096109907 := by
  have hc : boundaryPieceBlock 66556 54784 125 427 90 = 4077202841599181748096109907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54908. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 25981419411344662053206611130 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54909 through 54911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (54909 + i + 1) *
      refinedSplineSample (66556 - (54909 + i) + 1)) = 81937101433098033674433129 := by
  have hc : boundaryPieceBlock 66556 54909 3 427 89 = 81937101433098033674433129 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 54911. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 26063356512777760086881044259 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54912 through 55036.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (54912 + i + 1) *
      refinedSplineSample (66556 - (54912 + i) + 1)) = 2831917232271544015332695465 := by
  have hc : boundaryPieceBlock 66556 54912 125 428 89 = 2831917232271544015332695465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55036. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 28895273745049304102213739724 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55037 through 55039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (55037 + i + 1) *
      refinedSplineSample (66556 - (55037 + i) + 1)) = 55106444632144378574756339 := by
  have hc : boundaryPieceBlock 66556 55037 3 428 88 = 55106444632144378574756339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55039. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 28950380189681448480788496063 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55040 through 55164.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (55040 + i + 1) *
      refinedSplineSample (66556 - (55040 + i) + 1)) = 1860282541549328309874056021 := by
  have hc : boundaryPieceBlock 66556 55040 125 429 88 = 1860282541549328309874056021 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55164. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 30810662731230776790662552084 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55165 through 55167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (55165 + i + 1) *
      refinedSplineSample (66556 - (55165 + i) + 1)) = 35383171330352492294177968 := by
  have hc : boundaryPieceBlock 66556 55165 3 429 87 = 35383171330352492294177968 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55167. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 30846045902561129282956730052 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55168 through 55292.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (55168 + i + 1) *
      refinedSplineSample (66556 - (55168 + i) + 1)) = 1183888988743239517578430855 := by
  have hc : boundaryPieceBlock 66556 55168 125 430 87 = 1183888988743239517578430855 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55292. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32029934891304368800535160907 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55293 through 55295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (55293 + i + 1) *
      refinedSplineSample (66556 - (55293 + i) + 1)) = 22571123748041370546549362 := by
  have hc : boundaryPieceBlock 66556 55293 3 430 86 = 22571123748041370546549362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55295. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32052506015052410171081710269 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55296 through 55420.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (55296 + i + 1) *
      refinedSplineSample (66556 - (55296 + i) + 1)) = 783763900962561605347219652 := by
  have hc : boundaryPieceBlock 66556 55296 125 431 86 = 783763900962561605347219652 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55420. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32836269916014971776428929921 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55421 through 55423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (55421 + i + 1) *
      refinedSplineSample (66556 - (55421 + i) + 1)) = 16076877162218667732581426 := by
  have hc : boundaryPieceBlock 66556 55421 3 431 85 = 16076877162218667732581426 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 54400 through 55423. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32852346793177190444161511347 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 54400 through 55423.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_848 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (54400 + i + 1) *
      refinedSplineSample (66556 - (54400 + i) + 1)) = 32852346793177190444161511347 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
