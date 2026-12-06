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
/-- Verify the signed convolution on indices 4224 through 4348.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -94641227204652493834986921 := by
  have hc : boundaryPieceBlock 66556 4224 125 32 485 = -94641227204652493834986921 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4349 through 4351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (4349 + i + 1) *
      refinedSplineSample (66556 - (4349 + i) + 1)) = -2014962174268371531336365 := by
  have hc : boundaryPieceBlock 66556 4349 3 32 484 = -2014962174268371531336365 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4351. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -96656189378920865366323286 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4352 through 4476.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (4352 + i + 1) *
      refinedSplineSample (66556 - (4352 + i) + 1)) = -67082232200440094271727717 := by
  have hc : boundaryPieceBlock 66556 4352 125 33 484 = -67082232200440094271727717 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4476. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -163738421579360959638051003 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4477 through 4479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (4477 + i + 1) *
      refinedSplineSample (66556 - (4477 + i) + 1)) = -1142439854318815159642202 := by
  have hc : boundaryPieceBlock 66556 4477 3 33 483 = -1142439854318815159642202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4479. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -164880861433679774797693205 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4480 through 4604.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (4480 + i + 1) *
      refinedSplineSample (66556 - (4480 + i) + 1)) = -23896642240968015751295461 := by
  have hc : boundaryPieceBlock 66556 4480 125 34 483 = -23896642240968015751295461 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4604. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -188777503674647790548988666 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4605 through 4607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (4605 + i + 1) *
      refinedSplineSample (66556 - (4605 + i) + 1)) = 30614754019390870351851 := by
  have hc : boundaryPieceBlock 66556 4605 3 34 482 = 30614754019390870351851 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4607. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -188746888920628399678636815 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4608 through 4732.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (4608 + i + 1) *
      refinedSplineSample (66556 - (4608 + i) + 1)) = 27925044263965123798853934 := by
  have hc : boundaryPieceBlock 66556 4608 125 35 482 = 27925044263965123798853934 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4732. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -160821844656663275879782881 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4733 through 4735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (4733 + i + 1) *
      refinedSplineSample (66556 - (4733 + i) + 1)) = 1312869291677299412311174 := by
  have hc : boundaryPieceBlock 66556 4733 3 35 481 = 1312869291677299412311174 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4735. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -159508975364985976467471707 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4736 through 4860.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (4736 + i + 1) *
      refinedSplineSample (66556 - (4736 + i) + 1)) = 80398963661285542893065397 := by
  have hc : boundaryPieceBlock 66556 4736 125 36 481 = 80398963661285542893065397 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4860. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -79110011703700433574406310 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4861 through 4863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (4861 + i + 1) *
      refinedSplineSample (66556 - (4861 + i) + 1)) = 2520729636372936835941598 := by
  have hc : boundaryPieceBlock 66556 4861 3 36 480 = 2520729636372936835941598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4863. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = -76589282067327496738464712 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4864 through 4988.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (4864 + i + 1) *
      refinedSplineSample (66556 - (4864 + i) + 1)) = 126354373358438434718242603 := by
  have hc : boundaryPieceBlock 66556 4864 125 37 480 = 126354373358438434718242603 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4988. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 49765091291110937979777891 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4989 through 4991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (4989 + i + 1) *
      refinedSplineSample (66556 - (4989 + i) + 1)) = 3502586360076943878384025 := by
  have hc : boundaryPieceBlock 66556 4989 3 37 479 = 3502586360076943878384025 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 4991. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 53267677651187881858161916 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4992 through 5116.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (4992 + i + 1) *
      refinedSplineSample (66556 - (4992 + i) + 1)) = 162116662608095679648492745 := by
  have hc : boundaryPieceBlock 66556 4992 125 38 479 = 162116662608095679648492745 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5116. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 215384340259283561506654661 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5117 through 5119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (5117 + i + 1) *
      refinedSplineSample (66556 - (5117 + i) + 1)) = 4225024464136819565576142 := by
  have hc : boundaryPieceBlock 66556 5117 3 38 478 = 4225024464136819565576142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5119. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 219609364723420381072230803 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5120 through 5244.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (5120 + i + 1) *
      refinedSplineSample (66556 - (5120 + i) + 1)) = 184671342240627109075799369 := by
  have hc : boundaryPieceBlock 66556 5120 125 39 478 = 184671342240627109075799369 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5244. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 404280706964047490148030172 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5245 through 5247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (5245 + i + 1) *
      refinedSplineSample (66556 - (5245 + i) + 1)) = 4569862382672317483969202 := by
  have hc : boundaryPieceBlock 66556 5245 3 39 477 = 4569862382672317483969202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 4224 through 5247. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 408850569346719807631999374 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 4224 through 5247.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_64 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (4224 + i + 1) *
      refinedSplineSample (66556 - (4224 + i) + 1)) = 408850569346719807631999374 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
