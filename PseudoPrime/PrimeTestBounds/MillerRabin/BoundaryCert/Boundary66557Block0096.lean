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

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6272 through 6397.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -143522529220875499253592013 := by
  have hc : boundaryPieceBlock 66557 6272 126 48 469 = -143522529220875499253592013 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6398 through 6399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (6398 + i + 1) *
      refinedSplineSample (66557 - (6398 + i) + 1)) = -2347488884019473081588025 := by
  have hc : boundaryPieceBlock 66557 6398 2 48 468 = -2347488884019473081588025 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6399. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -145870018104894972335180038 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6400 through 6525.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (6400 + i + 1) *
      refinedSplineSample (66557 - (6400 + i) + 1)) = -145697051445522988637276515 := by
  have hc : boundaryPieceBlock 66557 6400 126 49 468 = -145697051445522988637276515 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6525. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -291567069550417960972456553 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6526 through 6527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (6526 + i + 1) *
      refinedSplineSample (66557 - (6526 + i) + 1)) = -2225230079681215153974957 := by
  have hc : boundaryPieceBlock 66557 6526 2 49 467 = -2225230079681215153974957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6527. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -293792299630099176126431510 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6528 through 6653.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (6528 + i + 1) *
      refinedSplineSample (66557 - (6528 + i) + 1)) = -128315724341563471823273286 := by
  have hc : boundaryPieceBlock 66557 6528 126 50 467 = -128315724341563471823273286 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6653. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -422108023971662647949704796 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6654 through 6655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (6654 + i + 1) *
      refinedSplineSample (66557 - (6654 + i) + 1)) = -1795842316026643727571875 := by
  have hc : boundaryPieceBlock 66557 6654 2 50 466 = -1795842316026643727571875 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6655. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -423903866287689291677276671 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6656 through 6781.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (6656 + i + 1) *
      refinedSplineSample (66557 - (6656 + i) + 1)) = -91164689108757184847021883 := by
  have hc : boundaryPieceBlock 66557 6656 126 51 466 = -91164689108757184847021883 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6781. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -515068555396446476524298554 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6782 through 6783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (6782 + i + 1) *
      refinedSplineSample (66557 - (6782 + i) + 1)) = -1053402747277845978119626 := by
  have hc : boundaryPieceBlock 66557 6782 2 51 465 = -1053402747277845978119626 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6783. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -516121958143724322502418180 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6784 through 6909.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (6784 + i + 1) *
      refinedSplineSample (66557 - (6784 + i) + 1)) = -37337418586047831705041698 := by
  have hc : boundaryPieceBlock 66557 6784 126 52 465 = -37337418586047831705041698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6909. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -553459376729772154207459878 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6910 through 6911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (6910 + i + 1) *
      refinedSplineSample (66557 - (6910 + i) + 1)) = -97023256437461957549569 := by
  have hc : boundaryPieceBlock 66557 6910 2 52 464 = -97023256437461957549569 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6911. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -553556399986209616165009447 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6912 through 7037.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (6912 + i + 1) *
      refinedSplineSample (66557 - (6912 + i) + 1)) = 29428646026123511283828884 := by
  have hc : boundaryPieceBlock 66557 6912 126 53 464 = 29428646026123511283828884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7037. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -524127753960086104881180563 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7038 through 7039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (7038 + i + 1) *
      refinedSplineSample (66557 - (7038 + i) + 1)) = 1059475793776049971758154 := by
  have hc : boundaryPieceBlock 66557 7038 2 53 463 = 1059475793776049971758154 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7039. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -523068278166310054909422409 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7040 through 7165.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (7040 + i + 1) *
      refinedSplineSample (66557 - (7040 + i) + 1)) = 106548072819414336818029643 := by
  have hc : boundaryPieceBlock 66557 7040 126 54 463 = 106548072819414336818029643 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7165. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -416520205346895718091392766 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7166 through 7167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (7166 + i + 1) *
      refinedSplineSample (66557 - (7166 + i) + 1)) = 2347096413015602565137087 := by
  have hc : boundaryPieceBlock 66557 7166 2 54 462 = 2347096413015602565137087 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7167. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -414173108933880115526255679 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7168 through 7293.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (7168 + i + 1) *
      refinedSplineSample (66557 - (7168 + i) + 1)) = 193598995584326556647567062 := by
  have hc : boundaryPieceBlock 66557 7168 126 55 462 = 193598995584326556647567062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7293. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -220574113349553558878688617 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7294 through 7295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (7294 + i + 1) *
      refinedSplineSample (66557 - (7294 + i) + 1)) = 3791526274896913902333981 := by
  have hc : boundaryPieceBlock 66557 7294 2 55 461 = 3791526274896913902333981 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7295. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -216782587074656644976354636 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66557 - (6272 + i) + 1)) = -216782587074656644976354636 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
