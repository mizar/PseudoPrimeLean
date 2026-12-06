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
/-- Verify the signed convolution on indices 58496 through 58620.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 586611273468962505835619180 := by
  have hc : boundaryPieceBlock 66556 58496 125 456 61 = 586611273468962505835619180 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58621 through 58623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (58621 + i + 1) *
      refinedSplineSample (66556 - (58621 + i) + 1)) = 14652510467746088623280642 := by
  have hc : boundaryPieceBlock 66556 58621 3 456 60 = 14652510467746088623280642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58623. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 601263783936708594458899822 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58624 through 58748.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (58624 + i + 1) *
      refinedSplineSample (66556 - (58624 + i) + 1)) = 583457980491293674462906295 := by
  have hc : boundaryPieceBlock 66556 58624 125 457 60 = 583457980491293674462906295 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58748. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 1184721764428002268921806117 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58749 through 58751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (58749 + i + 1) *
      refinedSplineSample (66556 - (58749 + i) + 1)) = 13141166479869041950147302 := by
  have hc : boundaryPieceBlock 66556 58749 3 457 59 = 13141166479869041950147302 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58751. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 1197862930907871310871953419 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58752 through 58876.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (58752 + i + 1) *
      refinedSplineSample (66556 - (58752 + i) + 1)) = 522314896881661804697485733 := by
  have hc : boundaryPieceBlock 66556 58752 125 458 59 = 522314896881661804697485733 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58876. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 1720177827789533115569439152 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58877 through 58879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (58877 + i + 1) *
      refinedSplineSample (66556 - (58877 + i) + 1)) = 11852243978854450840789168 := by
  have hc : boundaryPieceBlock 66556 58877 3 458 58 = 11852243978854450840789168 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58879. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 1732030071768387566410228320 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58880 through 59004.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (58880 + i + 1) *
      refinedSplineSample (66556 - (58880 + i) + 1)) = 446839545100824812588290666 := by
  have hc : boundaryPieceBlock 66556 58880 125 459 58 = 446839545100824812588290666 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59004. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 2178869616869212378998518986 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59005 through 59007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (59005 + i + 1) *
      refinedSplineSample (66556 - (59005 + i) + 1)) = 9533696146434338505854205 := by
  have hc : boundaryPieceBlock 66556 59005 3 459 57 = 9533696146434338505854205 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59007. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 2188403313015646717504373191 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59008 through 59132.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (59008 + i + 1) *
      refinedSplineSample (66556 - (59008 + i) + 1)) = 353027722641700479855941134 := by
  have hc : boundaryPieceBlock 66556 59008 125 460 57 = 353027722641700479855941134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59132. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 2541431035657347197360314325 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59133 through 59135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (59133 + i + 1) *
      refinedSplineSample (66556 - (59133 + i) + 1)) = 7459335800613896026705267 := by
  have hc : boundaryPieceBlock 66556 59133 3 460 56 = 7459335800613896026705267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59135. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 2548890371457961093387019592 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59136 through 59260.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (59136 + i + 1) *
      refinedSplineSample (66556 - (59136 + i) + 1)) = 273974395177808367608940659 := by
  have hc : boundaryPieceBlock 66556 59136 125 461 56 = 273974395177808367608940659 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59260. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 2822864766635769460995960251 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59261 through 59263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (59261 + i + 1) *
      refinedSplineSample (66556 - (59261 + i) + 1)) = 5679433361082460908626242 := by
  have hc : boundaryPieceBlock 66556 59261 3 461 55 = 5679433361082460908626242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59263. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 2828544199996851921904586493 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59264 through 59388.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (59264 + i + 1) *
      refinedSplineSample (66556 - (59264 + i) + 1)) = 191720726922715117747659219 := by
  have hc : boundaryPieceBlock 66556 59264 125 462 55 = 191720726922715117747659219 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59388. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3020264926919567039652245712 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59389 through 59391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (59389 + i + 1) *
      refinedSplineSample (66556 - (59389 + i) + 1)) = 3512845456737219998093299 := by
  have hc : boundaryPieceBlock 66556 59389 3 462 54 = 3512845456737219998093299 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59391. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3023777772376304259650339011 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59392 through 59516.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (59392 + i + 1) *
      refinedSplineSample (66556 - (59392 + i) + 1)) = 105387641050881316144399031 := by
  have hc : boundaryPieceBlock 66556 59392 125 463 54 = 105387641050881316144399031 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59516. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3129165413427185575794738042 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59517 through 59519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (59517 + i + 1) *
      refinedSplineSample (66556 - (59517 + i) + 1)) = 1582065052165638617295330 := by
  have hc : boundaryPieceBlock 66556 59517 3 463 53 = 1582065052165638617295330 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59519. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3130747478479351214412033372 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66556 - (58496 + i) + 1)) = 3130747478479351214412033372 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
