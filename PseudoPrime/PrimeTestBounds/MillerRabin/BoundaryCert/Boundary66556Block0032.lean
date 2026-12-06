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
/-- Verify the signed convolution on indices 2176 through 2300.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 28661161941065745480597024 := by
  have hc : boundaryPieceBlock 66556 2176 125 16 501 = 28661161941065745480597024 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2301 through 2303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (2301 + i + 1) *
      refinedSplineSample (66556 - (2301 + i) + 1)) = 875874408111470725509195 := by
  have hc : boundaryPieceBlock 66556 2301 3 16 500 = 875874408111470725509195 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2303. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 29537036349177216206106219 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2304 through 2428.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (2304 + i + 1) *
      refinedSplineSample (66556 - (2304 + i) + 1)) = 42319933395425283807433652 := by
  have hc : boundaryPieceBlock 66556 2304 125 17 500 = 42319933395425283807433652 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2428. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 71856969744602500013539871 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2429 through 2431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (2429 + i + 1) *
      refinedSplineSample (66556 - (2429 + i) + 1)) = 1139502689876100158127136 := by
  have hc : boundaryPieceBlock 66556 2429 3 17 499 = 1139502689876100158127136 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2431. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 72996472434478600171667007 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2432 through 2556.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (2432 + i + 1) *
      refinedSplineSample (66556 - (2432 + i) + 1)) = 52097106557628735705413607 := by
  have hc : boundaryPieceBlock 66556 2432 125 18 499 = 52097106557628735705413607 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2556. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 125093578992107335877080614 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2557 through 2559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (2557 + i + 1) *
      refinedSplineSample (66556 - (2557 + i) + 1)) = 1351687336545190941885829 := by
  have hc : boundaryPieceBlock 66556 2557 3 18 498 = 1351687336545190941885829 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2559. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 126445266328652526818966443 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2560 through 2684.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (2560 + i + 1) *
      refinedSplineSample (66556 - (2560 + i) + 1)) = 59832305809138621001790185 := by
  have hc : boundaryPieceBlock 66556 2560 125 19 498 = 59832305809138621001790185 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2684. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 186277572137791147820756628 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2685 through 2687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (2685 + i + 1) *
      refinedSplineSample (66556 - (2685 + i) + 1)) = 1501541667451928513650568 := by
  have hc : boundaryPieceBlock 66556 2685 3 19 497 = 1501541667451928513650568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2687. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 187779113805243076334407196 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2688 through 2812.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (2688 + i + 1) *
      refinedSplineSample (66556 - (2688 + i) + 1)) = 62943230099247594075108697 := by
  have hc : boundaryPieceBlock 66556 2688 125 20 497 = 62943230099247594075108697 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2812. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 250722343904490670409515893 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2813 through 2815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (2813 + i + 1) *
      refinedSplineSample (66556 - (2813 + i) + 1)) = 1490726071286507397496116 := by
  have hc : boundaryPieceBlock 66556 2813 3 20 496 = 1490726071286507397496116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2815. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 252213069975777177807012009 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2816 through 2940.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (2816 + i + 1) *
      refinedSplineSample (66556 - (2816 + i) + 1)) = 58744679044633311093493386 := by
  have hc : boundaryPieceBlock 66556 2816 125 21 496 = 58744679044633311093493386 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2940. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 310957749020410488900505395 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2941 through 2943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (2941 + i + 1) *
      refinedSplineSample (66556 - (2941 + i) + 1)) = 1302704477678350020708470 := by
  have hc : boundaryPieceBlock 66556 2941 3 21 495 = 1302704477678350020708470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2943. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 312260453498088838921213865 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2944 through 3068.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (2944 + i + 1) *
      refinedSplineSample (66556 - (2944 + i) + 1)) = 47912196248966731865850362 := by
  have hc : boundaryPieceBlock 66556 2944 125 22 495 = 47912196248966731865850362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3068. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 360172649747055570787064227 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3069 through 3071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (3069 + i + 1) *
      refinedSplineSample (66556 - (3069 + i) + 1)) = 985188586187998005836786 := by
  have hc : boundaryPieceBlock 66556 3069 3 22 494 = 985188586187998005836786 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3071. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 361157838333243568792901013 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3072 through 3196.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (3072 + i + 1) *
      refinedSplineSample (66556 - (3072 + i) + 1)) = 34555384289364757440218865 := by
  have hc : boundaryPieceBlock 66556 3072 125 23 494 = 34555384289364757440218865 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3196. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 395713222622608326233119878 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3197 through 3199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (3197 + i + 1) *
      refinedSplineSample (66556 - (3197 + i) + 1)) = 661829149076748413798680 := by
  have hc : boundaryPieceBlock 66556 3197 3 23 493 = 661829149076748413798680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3199. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 396375051771685074646918558 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66556 - (2176 + i) + 1)) = 396375051771685074646918558 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
