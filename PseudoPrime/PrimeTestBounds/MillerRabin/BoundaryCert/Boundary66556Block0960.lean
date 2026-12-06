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
/-- Verify the signed convolution on indices 61568 through 61692.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 126354373358438434718242603 := by
  have hc : boundaryPieceBlock 66556 61568 125 480 37 = 126354373358438434718242603 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61693 through 61695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (61693 + i + 1) *
      refinedSplineSample (66556 - (61693 + i) + 1)) = 2520729636372936835941598 := by
  have hc : boundaryPieceBlock 66556 61693 3 480 36 = 2520729636372936835941598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61695. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 128875102994811371554184201 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61696 through 61820.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (61696 + i + 1) *
      refinedSplineSample (66556 - (61696 + i) + 1)) = 80398963661285542893065397 := by
  have hc : boundaryPieceBlock 66556 61696 125 481 36 = 80398963661285542893065397 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61820. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 209274066656096914447249598 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61821 through 61823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (61821 + i + 1) *
      refinedSplineSample (66556 - (61821 + i) + 1)) = 1312869291677299412311174 := by
  have hc : boundaryPieceBlock 66556 61821 3 481 35 = 1312869291677299412311174 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61823. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 210586935947774213859560772 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61824 through 61948.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (61824 + i + 1) *
      refinedSplineSample (66556 - (61824 + i) + 1)) = 27925044263965123798853934 := by
  have hc : boundaryPieceBlock 66556 61824 125 482 35 = 27925044263965123798853934 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61948. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 238511980211739337658414706 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61949 through 61951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (61949 + i + 1) *
      refinedSplineSample (66556 - (61949 + i) + 1)) = 30614754019390870351851 := by
  have hc : boundaryPieceBlock 66556 61949 3 482 34 = 30614754019390870351851 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61951. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 238542594965758728528766557 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61952 through 62076.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (61952 + i + 1) *
      refinedSplineSample (66556 - (61952 + i) + 1)) = -23896642240968015751295461 := by
  have hc : boundaryPieceBlock 66556 61952 125 483 34 = -23896642240968015751295461 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62076. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 214645952724790712777471096 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62077 through 62079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (62077 + i + 1) *
      refinedSplineSample (66556 - (62077 + i) + 1)) = -1142439854318815159642202 := by
  have hc : boundaryPieceBlock 66556 62077 3 483 33 = -1142439854318815159642202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62079. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 213503512870471897617828894 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62080 through 62204.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (62080 + i + 1) *
      refinedSplineSample (66556 - (62080 + i) + 1)) = -67082232200440094271727717 := by
  have hc : boundaryPieceBlock 66556 62080 125 484 33 = -67082232200440094271727717 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62204. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 146421280670031803346101177 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62205 through 62207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (62205 + i + 1) *
      refinedSplineSample (66556 - (62205 + i) + 1)) = -2014962174268371531336365 := by
  have hc : boundaryPieceBlock 66556 62205 3 484 32 = -2014962174268371531336365 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62207. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 144406318495763431814764812 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62208 through 62332.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (62208 + i + 1) *
      refinedSplineSample (66556 - (62208 + i) + 1)) = -94641227204652493834986921 := by
  have hc : boundaryPieceBlock 66556 62208 125 485 32 = -94641227204652493834986921 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62332. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 49765091291110937979777891 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62333 through 62335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (62333 + i + 1) *
      refinedSplineSample (66556 - (62333 + i) + 1)) = -2461135388599696575480120 := by
  have hc : boundaryPieceBlock 66556 62333 3 485 31 = -2461135388599696575480120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62335. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = 47303955902511241404297771 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62336 through 62460.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (62336 + i + 1) *
      refinedSplineSample (66556 - (62336 + i) + 1)) = -105421955387819065561856390 := by
  have hc : boundaryPieceBlock 66556 62336 125 486 31 = -105421955387819065561856390 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62460. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -58117999485307824157558619 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62461 through 62463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (62461 + i + 1) *
      refinedSplineSample (66556 - (62461 + i) + 1)) = -2553649625703418266469960 := by
  have hc : boundaryPieceBlock 66556 62461 3 486 30 = -2553649625703418266469960 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62463. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -60671649111011242424028579 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62464 through 62588.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (62464 + i + 1) *
      refinedSplineSample (66556 - (62464 + i) + 1)) = -105095849653259348220994469 := by
  have hc : boundaryPieceBlock 66556 62464 125 487 30 = -105095849653259348220994469 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62588. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -165767498764270590645023048 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62589 through 62591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (62589 + i + 1) *
      refinedSplineSample (66556 - (62589 + i) + 1)) = -2460632844765371889016139 := by
  have hc : boundaryPieceBlock 66556 62589 3 487 29 = -2460632844765371889016139 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62591. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -168228131609035962534039187 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 61568 through 62591.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_960 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66556 - (61568 + i) + 1)) = -168228131609035962534039187 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
