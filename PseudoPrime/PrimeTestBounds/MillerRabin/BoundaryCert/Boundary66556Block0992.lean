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
/-- Verify the signed convolution on indices 63616 through 63740.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 58744679044633311093493386 := by
  have hc : boundaryPieceBlock 66556 63616 125 496 21 = 58744679044633311093493386 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63741 through 63743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (63741 + i + 1) *
      refinedSplineSample (66556 - (63741 + i) + 1)) = 1490726071286507397496116 := by
  have hc : boundaryPieceBlock 66556 63741 3 496 20 = 1490726071286507397496116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63743. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 60235405115919818490989502 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63744 through 63868.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (63744 + i + 1) *
      refinedSplineSample (66556 - (63744 + i) + 1)) = 62943230099247594075108697 := by
  have hc : boundaryPieceBlock 66556 63744 125 497 20 = 62943230099247594075108697 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63868. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 123178635215167412566098199 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63869 through 63871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (63869 + i + 1) *
      refinedSplineSample (66556 - (63869 + i) + 1)) = 1501541667451928513650568 := by
  have hc : boundaryPieceBlock 66556 63869 3 497 19 = 1501541667451928513650568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63871. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 124680176882619341079748767 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63872 through 63996.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (63872 + i + 1) *
      refinedSplineSample (66556 - (63872 + i) + 1)) = 59832305809138621001790185 := by
  have hc : boundaryPieceBlock 66556 63872 125 498 19 = 59832305809138621001790185 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63996. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 184512482691757962081538952 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63997 through 63999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (63997 + i + 1) *
      refinedSplineSample (66556 - (63997 + i) + 1)) = 1351687336545190941885829 := by
  have hc : boundaryPieceBlock 66556 63997 3 498 18 = 1351687336545190941885829 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63999. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 185864170028303153023424781 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64000 through 64124.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (64000 + i + 1) *
      refinedSplineSample (66556 - (64000 + i) + 1)) = 52097106557628735705413607 := by
  have hc : boundaryPieceBlock 66556 64000 125 499 18 = 52097106557628735705413607 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64124. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 237961276585931888728838388 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64125 through 64127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (64125 + i + 1) *
      refinedSplineSample (66556 - (64125 + i) + 1)) = 1139502689876100158127136 := by
  have hc : boundaryPieceBlock 66556 64125 3 499 17 = 1139502689876100158127136 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64127. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 239100779275807988886965524 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64128 through 64252.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (64128 + i + 1) *
      refinedSplineSample (66556 - (64128 + i) + 1)) = 42319933395425283807433652 := by
  have hc : boundaryPieceBlock 66556 64128 125 500 17 = 42319933395425283807433652 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64252. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 281420712671233272694399176 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64253 through 64255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (64253 + i + 1) *
      refinedSplineSample (66556 - (64253 + i) + 1)) = 875874408111470725509195 := by
  have hc : boundaryPieceBlock 66556 64253 3 500 16 = 875874408111470725509195 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64255. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 282296587079344743419908371 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64256 through 64380.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (64256 + i + 1) *
      refinedSplineSample (66556 - (64256 + i) + 1)) = 28661161941065745480597024 := by
  have hc : boundaryPieceBlock 66556 64256 125 501 16 = 28661161941065745480597024 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64380. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 310957749020410488900505395 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64381 through 64383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (64381 + i + 1) *
      refinedSplineSample (66556 - (64381 + i) + 1)) = 480824921380285673901995 := by
  have hc : boundaryPieceBlock 66556 64381 3 501 15 = 480824921380285673901995 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64383. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 311438573941790774574407390 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64384 through 64508.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (64384 + i + 1) *
      refinedSplineSample (66556 - (64384 + i) + 1)) = 10111763303640623467221031 := by
  have hc : boundaryPieceBlock 66556 64384 125 502 15 = 10111763303640623467221031 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64508. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 321550337245431398041628421 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64509 through 64511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (64509 + i + 1) *
      refinedSplineSample (66556 - (64509 + i) + 1)) = -6125656226105428489557 := by
  have hc : boundaryPieceBlock 66556 64509 3 502 14 = -6125656226105428489557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64511. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 321544211589205292613138864 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64512 through 64636.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (64512 + i + 1) *
      refinedSplineSample (66556 - (64512 + i) + 1)) = -10995739106028461987799542 := by
  have hc : boundaryPieceBlock 66556 64512 125 503 14 = -10995739106028461987799542 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64636. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 310548472483176830625339322 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64637 through 64639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (64637 + i + 1) *
      refinedSplineSample (66556 - (64637 + i) + 1)) = -529119821423227429599805 := by
  have hc : boundaryPieceBlock 66556 64637 3 503 13 = -529119821423227429599805 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64639. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 310019352661753603195739517 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66556 - (63616 + i) + 1)) = 310019352661753603195739517 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
