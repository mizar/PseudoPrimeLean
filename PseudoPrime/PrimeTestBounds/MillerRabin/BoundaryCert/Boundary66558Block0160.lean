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
/-- Verify the signed convolution on indices 10368 through 10494.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 1917895466649540071103669532 := by
  have hc : boundaryPieceBlock 66558 10368 127 80 437 = 1917895466649540071103669532 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10495 through 10495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (10495 + i + 1) *
      refinedSplineSample (66558 - (10495 + i) + 1)) = 13876193519586138614221356 := by
  have hc : boundaryPieceBlock 66558 10495 1 80 436 = 13876193519586138614221356 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10495. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 1931771660169126209717890888 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10496 through 10622.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (10496 + i + 1) *
      refinedSplineSample (66558 - (10496 + i) + 1)) = 1592216298246766684863893343 := by
  have hc : boundaryPieceBlock 66558 10496 127 81 436 = 1592216298246766684863893343 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10622. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 3523987958415892894581784231 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10623 through 10623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (10623 + i + 1) *
      refinedSplineSample (66558 - (10623 + i) + 1)) = 11169248042461081559803080 := by
  have hc : boundaryPieceBlock 66558 10623 1 81 435 = 11169248042461081559803080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10623. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 3535157206458353976141587311 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10624 through 10750.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (10624 + i + 1) *
      refinedSplineSample (66558 - (10624 + i) + 1)) = 1243895974797785951620784374 := by
  have hc : boundaryPieceBlock 66558 10624 127 82 435 = 1243895974797785951620784374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10750. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 4779053181256139927762371685 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10751 through 10751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (10751 + i + 1) *
      refinedSplineSample (66558 - (10751 + i) + 1)) = 8462325956227982211227976 := by
  have hc : boundaryPieceBlock 66558 10751 1 82 434 = 8462325956227982211227976 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10751. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 4787515507212367909973599661 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10752 through 10878.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (10752 + i + 1) *
      refinedSplineSample (66558 - (10752 + i) + 1)) = 927342628441563104829014236 := by
  have hc : boundaryPieceBlock 66558 10752 127 83 434 = 927342628441563104829014236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10878. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 5714858135653931014802613897 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10879 through 10879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (10879 + i + 1) *
      refinedSplineSample (66558 - (10879 + i) + 1)) = 6269649528291454766642040 := by
  have hc : boundaryPieceBlock 66558 10879 1 83 433 = 6269649528291454766642040 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10879. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 5721127785182222469569255937 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10880 through 11006.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (10880 + i + 1) *
      refinedSplineSample (66558 - (10880 + i) + 1)) = 708383893539464751351010080 := by
  have hc : boundaryPieceBlock 66558 10880 127 84 433 = 708383893539464751351010080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11006. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 6429511678721687220920266017 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11007 through 11007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (11007 + i + 1) *
      refinedSplineSample (66558 - (11007 + i) + 1)) = 5092934860955714115296400 := by
  have hc : boundaryPieceBlock 66558 11007 1 84 432 = 5092934860955714115296400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11007. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 6434604613582642935035562417 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11008 through 11134.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (11008 + i + 1) *
      refinedSplineSample (66558 - (11008 + i) + 1)) = 646346440300528611592736962 := by
  have hc : boundaryPieceBlock 66558 11008 127 85 432 = 646346440300528611592736962 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11134. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 7080951053883171546628299379 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11135 through 11135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (11135 + i + 1) *
      refinedSplineSample (66558 - (11135 + i) + 1)) = 5367327900335041493202954 := by
  have hc : boundaryPieceBlock 66558 11135 1 85 431 = 5367327900335041493202954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11135. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 7086318381783506588121502333 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11136 through 11262.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (11136 + i + 1) *
      refinedSplineSample (66558 - (11136 + i) + 1)) = 798708419609744452648700850 := by
  have hc : boundaryPieceBlock 66558 11136 127 86 431 = 798708419609744452648700850 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11262. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 7885026801393251040770203183 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11263 through 11263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (11263 + i + 1) *
      refinedSplineSample (66558 - (11263 + i) + 1)) = 7547869272085308978699400 := by
  have hc : boundaryPieceBlock 66558 11263 1 86 430 = 7547869272085308978699400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11263. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 7892574670665336349748902583 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11264 through 11390.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (11264 + i + 1) *
      refinedSplineSample (66558 - (11264 + i) + 1)) = 1207317745576185134437260900 := by
  have hc : boundaryPieceBlock 66558 11264 127 87 430 = 1207317745576185134437260900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11390. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 9099892416241521484186163483 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11391 through 11391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (11391 + i + 1) *
      refinedSplineSample (66558 - (11391 + i) + 1)) = 11835359436189631565380680 := by
  have hc : boundaryPieceBlock 66558 11391 1 87 429 = 11835359436189631565380680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11391. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 9111727775677711115751544163 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66558 - (10368 + i) + 1)) = 9111727775677711115751544163 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
