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
/-- Verify the signed convolution on indices 7296 through 7420.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 273974395177808367608940659 := by
  have hc : boundaryPieceBlock 66556 7296 125 56 461 = 273974395177808367608940659 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7421 through 7423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (7421 + i + 1) *
      refinedSplineSample (66556 - (7421 + i) + 1)) = 7459335800613896026705267 := by
  have hc : boundaryPieceBlock 66556 7421 3 56 460 = 7459335800613896026705267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7423. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 281433730978422263635645926 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7424 through 7548.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (7424 + i + 1) *
      refinedSplineSample (66556 - (7424 + i) + 1)) = 353027722641700479855941134 := by
  have hc : boundaryPieceBlock 66556 7424 125 57 460 = 353027722641700479855941134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7548. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 634461453620122743491587060 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7549 through 7551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (7549 + i + 1) *
      refinedSplineSample (66556 - (7549 + i) + 1)) = 9533696146434338505854205 := by
  have hc : boundaryPieceBlock 66556 7549 3 57 459 = 9533696146434338505854205 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7551. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 643995149766557081997441265 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7552 through 7676.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (7552 + i + 1) *
      refinedSplineSample (66556 - (7552 + i) + 1)) = 446839545100824812588290666 := by
  have hc : boundaryPieceBlock 66556 7552 125 58 459 = 446839545100824812588290666 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7676. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 1090834694867381894585731931 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7677 through 7679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (7677 + i + 1) *
      refinedSplineSample (66556 - (7677 + i) + 1)) = 11852243978854450840789168 := by
  have hc : boundaryPieceBlock 66556 7677 3 58 458 = 11852243978854450840789168 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7679. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 1102686938846236345426521099 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7680 through 7804.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (7680 + i + 1) *
      refinedSplineSample (66556 - (7680 + i) + 1)) = 522314896881661804697485733 := by
  have hc : boundaryPieceBlock 66556 7680 125 59 458 = 522314896881661804697485733 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7804. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 1625001835727898150124006832 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7805 through 7807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (7805 + i + 1) *
      refinedSplineSample (66556 - (7805 + i) + 1)) = 13141166479869041950147302 := by
  have hc : boundaryPieceBlock 66556 7805 3 59 457 = 13141166479869041950147302 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7807. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 1638143002207767192074154134 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7808 through 7932.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (7808 + i + 1) *
      refinedSplineSample (66556 - (7808 + i) + 1)) = 583457980491293674462906295 := by
  have hc : boundaryPieceBlock 66556 7808 125 60 457 = 583457980491293674462906295 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7932. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 2221600982699060866537060429 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7933 through 7935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (7933 + i + 1) *
      refinedSplineSample (66556 - (7933 + i) + 1)) = 14652510467746088623280642 := by
  have hc : boundaryPieceBlock 66556 7933 3 60 456 = 14652510467746088623280642 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 7935. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 2236253493166806955160341071 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7936 through 8060.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (7936 + i + 1) *
      refinedSplineSample (66556 - (7936 + i) + 1)) = 586611273468962505835619180 := by
  have hc : boundaryPieceBlock 66556 7936 125 61 456 = 586611273468962505835619180 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8060. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 2822864766635769460995960251 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8061 through 8063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (8061 + i + 1) *
      refinedSplineSample (66556 - (8061 + i) + 1)) = 13267401963518851844788592 := by
  have hc : boundaryPieceBlock 66556 8061 3 61 455 = 13267401963518851844788592 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8063. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 2836132168599288312840748843 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8064 through 8188.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (8064 + i + 1) *
      refinedSplineSample (66556 - (8064 + i) + 1)) = 536877379423524953499002627 := by
  have hc : boundaryPieceBlock 66556 8064 125 62 455 = 536877379423524953499002627 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8188. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3373009548022813266339751470 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8189 through 8191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (8189 + i + 1) *
      refinedSplineSample (66556 - (8189 + i) + 1)) = 12247898080667162320884860 := by
  have hc : boundaryPieceBlock 66556 8189 3 62 454 = 12247898080667162320884860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8191. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3385257446103480428660636330 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8192 through 8316.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (8192 + i + 1) *
      refinedSplineSample (66556 - (8192 + i) + 1)) = 424372231809226082777857481 := by
  have hc : boundaryPieceBlock 66556 8192 125 63 454 = 424372231809226082777857481 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8316. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3809629677912706511438493811 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8317 through 8319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (8317 + i + 1) *
      refinedSplineSample (66556 - (8317 + i) + 1)) = 7592310113617085587407992 := by
  have hc : boundaryPieceBlock 66556 8317 3 63 453 = 7592310113617085587407992 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 7296 through 8319. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3817221988026323597025901803 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 7296 through 8319.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_112 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (7296 + i + 1) *
      refinedSplineSample (66556 - (7296 + i) + 1)) = 3817221988026323597025901803 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
