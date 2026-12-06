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
/-- Verify the signed convolution on indices 2176 through 2302.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 29241347691299673340043114 := by
  have hc : boundaryPieceBlock 66558 2176 127 16 501 = 29241347691299673340043114 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2303 through 2303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (2303 + i + 1) *
      refinedSplineSample (66558 - (2303 + i) + 1)) = 292804317356690342924235 := by
  have hc : boundaryPieceBlock 66558 2303 1 16 500 = 292804317356690342924235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2303. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 29534152008656363682967349 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2304 through 2430.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (2304 + i + 1) *
      refinedSplineSample (66558 - (2304 + i) + 1)) = 43074812008977940800868195 := by
  have hc : boundaryPieceBlock 66558 2304 127 17 500 = 43074812008977940800868195 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2430. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 72608964017634304483835544 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2431 through 2431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (2431 + i + 1) *
      refinedSplineSample (66558 - (2431 + i) + 1)) = 380380188905505407412640 := by
  have hc : boundaryPieceBlock 66558 2431 1 17 499 = 380380188905505407412640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2431. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 72989344206539809891248184 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2432 through 2558.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (2432 + i + 1) *
      refinedSplineSample (66558 - (2432 + i) + 1)) = 52992579688902290611536840 := by
  have hc : boundaryPieceBlock 66558 2432 127 18 499 = 52992579688902290611536840 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2558. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 125981923895442100502785024 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2559 through 2559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (2559 + i + 1) *
      refinedSplineSample (66558 - (2559 + i) + 1)) = 450994839954704684466200 := by
  have hc : boundaryPieceBlock 66558 2559 1 18 498 = 450994839954704684466200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2559. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 126432918735396805187251224 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2560 through 2686.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (2560 + i + 1) *
      refinedSplineSample (66558 - (2560 + i) + 1)) = 60827168643066697254682427 := by
  have hc : boundaryPieceBlock 66558 2560 127 19 498 = 60827168643066697254682427 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2686. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 187260087378463502441933651 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2687 through 2687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (2687 + i + 1) *
      refinedSplineSample (66558 - (2687 + i) + 1)) = 500689484415793442938680 := by
  have hc : boundaryPieceBlock 66558 2687 1 19 497 = 500689484415793442938680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2687. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 187760776862879295884872331 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2688 through 2814.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (2688 + i + 1) *
      refinedSplineSample (66558 - (2688 + i) + 1)) = 63931056596283788189421894 := by
  have hc : boundaryPieceBlock 66558 2688 127 20 497 = 63931056596283788189421894 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2814. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 251691833459163084074294225 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2815 through 2815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (2815 + i + 1) *
      refinedSplineSample (66558 - (2815 + i) + 1)) = 496607503124931733046862 := by
  have hc : boundaryPieceBlock 66558 2815 1 20 496 = 496607503124931733046862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2815. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 252188440962288015807341087 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2816 through 2942.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (2816 + i + 1) *
      refinedSplineSample (66558 - (2816 + i) + 1)) = 59608007113217810946127957 := by
  have hc : boundaryPieceBlock 66558 2816 127 21 496 = 59608007113217810946127957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2942. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 311796448075505826753469044 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2943 through 2943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (2943 + i + 1) *
      refinedSplineSample (66558 - (2943 + i) + 1)) = 433512701296987750911384 := by
  have hc : boundaryPieceBlock 66558 2943 1 21 495 = 433512701296987750911384 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2943. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 312229960776802814504380428 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2944 through 3070.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (2944 + i + 1) *
      refinedSplineSample (66558 - (2944 + i) + 1)) = 48565135876638931152192717 := by
  have hc : boundaryPieceBlock 66558 2944 127 22 495 = 48565135876638931152192717 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3070. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 360795096653441745656573145 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3071 through 3071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (3071 + i + 1) *
      refinedSplineSample (66558 - (3071 + i) + 1)) = 327474066673547754805710 := by
  have hc : boundaryPieceBlock 66558 3071 1 22 494 = 327474066673547754805710 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3071. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 361122570720115293411378855 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3072 through 3198.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (3072 + i + 1) *
      refinedSplineSample (66558 - (3072 + i) + 1)) = 34994149792297781706495106 := by
  have hc : boundaryPieceBlock 66558 3072 127 23 494 = 34994149792297781706495106 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3198. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 396116720512413075117873961 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3199 through 3199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (3199 + i + 1) *
      refinedSplineSample (66558 - (3199 + i) + 1)) = 219624642349148129369955 := by
  have hc : boundaryPieceBlock 66558 3199 1 23 493 = 219624642349148129369955 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3199. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 396336345154762223247243916 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66558 - (2176 + i) + 1)) = 396336345154762223247243916 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
