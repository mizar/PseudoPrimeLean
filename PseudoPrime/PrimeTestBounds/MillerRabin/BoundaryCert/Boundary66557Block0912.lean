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
/-- Verify the signed convolution on indices 58496 through 58621.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 591009522220568394879601737 := by
  have hc : boundaryPieceBlock 66557 58496 126 456 61 = 591009522220568394879601737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58622 through 58623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (58622 + i + 1) *
      refinedSplineSample (66557 - (58622 + i) + 1)) = 9769461669406545444262242 := by
  have hc : boundaryPieceBlock 66557 58622 2 456 60 = 9769461669406545444262242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58623. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 600778983889974940323863979 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58624 through 58749.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (58624 + i + 1) *
      refinedSplineSample (66557 - (58624 + i) + 1)) = 588311826810174374833618333 := by
  have hc : boundaryPieceBlock 66557 58624 126 457 60 = 588311826810174374833618333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58749. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 1189090810700149315157482312 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58750 through 58751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (58750 + i + 1) *
      refinedSplineSample (66557 - (58750 + i) + 1)) = 8763411995327367944648838 := by
  have hc : boundaryPieceBlock 66557 58750 2 457 59 = 8763411995327367944648838 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58751. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 1197854222695476683102131150 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58752 through 58877.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (58752 + i + 1) *
      refinedSplineSample (66557 - (58752 + i) + 1)) = 526666507526449897790420793 := by
  have hc : boundaryPieceBlock 66557 58752 126 458 59 = 526666507526449897790420793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58877. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 1724520730221926580892551943 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58878 through 58879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (58878 + i + 1) *
      refinedSplineSample (66557 - (58878 + i) + 1)) = 7906386359185453643990024 := by
  have hc : boundaryPieceBlock 66557 58878 2 458 58 = 7906386359185453643990024 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58879. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 1732427116581112034536541967 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58880 through 59005.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (58880 + i + 1) *
      refinedSplineSample (66557 - (58880 + i) + 1)) = 450763006627805071826164122 := by
  have hc : boundaryPieceBlock 66557 58880 126 459 58 = 450763006627805071826164122 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59005. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 2183190123208917106362706089 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59006 through 59007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (59006 + i + 1) *
      refinedSplineSample (66557 - (59006 + i) + 1)) = 6361230479531471802292001 := by
  have hc : boundaryPieceBlock 66557 59006 2 459 57 = 6361230479531471802292001 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59007. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 2189551353688448578164998090 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59008 through 59133.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (59008 + i + 1) *
      refinedSplineSample (66557 - (59008 + i) + 1)) = 356182485669404738684883805 := by
  have hc : boundaryPieceBlock 66557 59008 126 460 57 = 356182485669404738684883805 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59133. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 2545733839357853316849881895 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59134 through 59135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (59134 + i + 1) *
      refinedSplineSample (66557 - (59134 + i) + 1)) = 4977353586698995696619539 := by
  have hc : boundaryPieceBlock 66557 59134 2 460 56 = 4977353586698995696619539 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59135. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 2550711192944552312546501434 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59136 through 59261.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (59136 + i + 1) *
      refinedSplineSample (66557 - (59136 + i) + 1)) = 276442635890447261336024487 := by
  have hc : boundaryPieceBlock 66557 59136 126 461 56 = 276442635890447261336024487 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59261. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 2827153828834999573882525921 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59262 through 59263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (59262 + i + 1) *
      refinedSplineSample (66557 - (59262 + i) + 1)) = 3791526274896913902333981 := by
  have hc : boundaryPieceBlock 66557 59262 2 461 55 = 3791526274896913902333981 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59263. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 2830945355109896487784859902 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59264 through 59389.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (59264 + i + 1) *
      refinedSplineSample (66557 - (59264 + i) + 1)) = 193598995584326556647567062 := by
  have hc : boundaryPieceBlock 66557 59264 126 462 55 = 193598995584326556647567062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59389. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3024544350694223044432426964 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59390 through 59391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (59390 + i + 1) *
      refinedSplineSample (66557 - (59390 + i) + 1)) = 2347096413015602565137087 := by
  have hc : boundaryPieceBlock 66557 59390 2 462 54 = 2347096413015602565137087 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59391. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3026891447107238646997564051 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59392 through 59517.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (59392 + i + 1) *
      refinedSplineSample (66557 - (59392 + i) + 1)) = 106548072819414336818029643 := by
  have hc : boundaryPieceBlock 66557 59392 126 463 54 = 106548072819414336818029643 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59517. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3133439519926652983815593694 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59518 through 59519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (59518 + i + 1) *
      refinedSplineSample (66557 - (59518 + i) + 1)) = 1059475793776049971758154 := by
  have hc : boundaryPieceBlock 66557 59518 2 463 53 = 1059475793776049971758154 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59519. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3134498995720429033787351848 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66557 - (58496 + i) + 1)) = 3134498995720429033787351848 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
