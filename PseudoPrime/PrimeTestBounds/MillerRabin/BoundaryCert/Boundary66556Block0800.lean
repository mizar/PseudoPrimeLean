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
/-- Verify the signed convolution on indices 51328 through 51452.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 65410853167688256766228018907 := by
  have hc : boundaryPieceBlock 66556 51328 125 400 117 = 65410853167688256766228018907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51453 through 51455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (51453 + i + 1) *
      refinedSplineSample (66556 - (51453 + i) + 1)) = 1340402114467701211588852152 := by
  have hc : boundaryPieceBlock 66556 51453 3 400 116 = 1340402114467701211588852152 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51455. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 66751255282155957977816871059 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51456 through 51580.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (51456 + i + 1) *
      refinedSplineSample (66556 - (51456 + i) + 1)) = 46984610583848679841465568267 := by
  have hc : boundaryPieceBlock 66556 51456 125 401 116 = 46984610583848679841465568267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51580. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 113735865866004637819282439326 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51581 through 51583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (51581 + i + 1) *
      refinedSplineSample (66556 - (51581 + i) + 1)) = 924146425918413098240395448 := by
  have hc : boundaryPieceBlock 66556 51581 3 401 115 = 924146425918413098240395448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51583. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 114660012291923050917522834774 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51584 through 51708.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (51584 + i + 1) *
      refinedSplineSample (66556 - (51584 + i) + 1)) = 30835937809190617689639107118 := by
  have hc : boundaryPieceBlock 66556 51584 125 402 115 = 30835937809190617689639107118 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51708. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 145495950101113668607161941892 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51709 through 51711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (51709 + i + 1) *
      refinedSplineSample (66556 - (51709 + i) + 1)) = 566381418640932823602923028 := by
  have hc : boundaryPieceBlock 66556 51709 3 402 114 = 566381418640932823602923028 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51711. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 146062331519754601430764864920 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51712 through 51836.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (51712 + i + 1) *
      refinedSplineSample (66556 - (51712 + i) + 1)) = 17237484279008818703503318813 := by
  have hc : boundaryPieceBlock 66556 51712 125 403 114 = 17237484279008818703503318813 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51836. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 163299815798763420134268183733 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51837 through 51839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (51837 + i + 1) *
      refinedSplineSample (66556 - (51837 + i) + 1)) = 271979995011144919964145772 := by
  have hc : boundaryPieceBlock 66556 51837 3 403 113 = 271979995011144919964145772 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51839. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 163571795793774565054232329505 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51840 through 51964.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (51840 + i + 1) *
      refinedSplineSample (66556 - (51840 + i) + 1)) = 6325854603446780094502103441 := by
  have hc : boundaryPieceBlock 66556 51840 125 404 113 = 6325854603446780094502103441 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51964. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 169897650397221345148734432946 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51965 through 51967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (51965 + i + 1) *
      refinedSplineSample (66556 - (51965 + i) + 1)) = 42657394544429427198894645 := by
  have hc : boundaryPieceBlock 66556 51965 3 404 112 = 42657394544429427198894645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 51967. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 169940307791765774575933327591 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51968 through 52092.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (51968 + i + 1) *
      refinedSplineSample (66556 - (51968 + i) + 1)) = -1891036081722917129273043853 := by
  have hc : boundaryPieceBlock 66556 51968 125 405 112 = -1891036081722917129273043853 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52092. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 168049271710042857446660283738 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52093 through 52095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (52093 + i + 1) *
      refinedSplineSample (66556 - (52093 + i) + 1)) = -122860660861686967480870997 := by
  have hc : boundaryPieceBlock 66556 52093 3 405 111 = -122860660861686967480870997 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52095. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 167926411049181170479179412741 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52096 through 52220.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (52096 + i + 1) *
      refinedSplineSample (66556 - (52096 + i) + 1)) = -7518995646069617042490313715 := by
  have hc : boundaryPieceBlock 66556 52096 125 406 111 = -7518995646069617042490313715 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52220. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 160407415403111553436689099026 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52221 through 52223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (52221 + i + 1) *
      refinedSplineSample (66556 - (52221 + i) + 1)) = -228314653762974161203640336 := by
  have hc : boundaryPieceBlock 66556 52221 3 406 110 = -228314653762974161203640336 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52223. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 160179100749348579275485458690 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52224 through 52348.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (52224 + i + 1) *
      refinedSplineSample (66556 - (52224 + i) + 1)) = -10761255371260179312447880798 := by
  have hc : boundaryPieceBlock 66556 52224 125 407 110 = -10761255371260179312447880798 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52348. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 149417845378088399963037577892 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52349 through 52351.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (52349 + i + 1) *
      refinedSplineSample (66556 - (52349 + i) + 1)) = -279668142522348691765744986 := by
  have hc : boundaryPieceBlock 66556 52349 3 407 109 = -279668142522348691765744986 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 51328 through 52351. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 149138177235566051271271832906 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 51328 through 52351.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_800 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (51328 + i + 1) *
      refinedSplineSample (66556 - (51328 + i) + 1)) = 149138177235566051271271832906 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
