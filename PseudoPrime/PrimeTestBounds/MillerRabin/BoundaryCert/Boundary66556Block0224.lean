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
/-- Verify the signed convolution on indices 14464 through 14588.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = -1891036081722917129273043853 := by
  have hc : boundaryPieceBlock 66556 14464 125 112 405 = -1891036081722917129273043853 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14589 through 14591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (14589 + i + 1) *
      refinedSplineSample (66556 - (14589 + i) + 1)) = 42657394544429427198894645 := by
  have hc : boundaryPieceBlock 66556 14589 3 112 404 = 42657394544429427198894645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14591. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = -1848378687178487702074149208 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14592 through 14716.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (14592 + i + 1) *
      refinedSplineSample (66556 - (14592 + i) + 1)) = 6325854603446780094502103441 := by
  have hc : boundaryPieceBlock 66556 14592 125 113 404 = 6325854603446780094502103441 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14716. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 4477475916268292392427954233 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14717 through 14719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (14717 + i + 1) *
      refinedSplineSample (66556 - (14717 + i) + 1)) = 271979995011144919964145772 := by
  have hc : boundaryPieceBlock 66556 14717 3 113 403 = 271979995011144919964145772 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14719. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 4749455911279437312392100005 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14720 through 14844.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (14720 + i + 1) *
      refinedSplineSample (66556 - (14720 + i) + 1)) = 17237484279008818703503318813 := by
  have hc : boundaryPieceBlock 66556 14720 125 114 403 = 17237484279008818703503318813 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14844. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 21986940190288256015895418818 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14845 through 14847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (14845 + i + 1) *
      refinedSplineSample (66556 - (14845 + i) + 1)) = 566381418640932823602923028 := by
  have hc : boundaryPieceBlock 66556 14845 3 114 402 = 566381418640932823602923028 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14847. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 22553321608929188839498341846 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14848 through 14972.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (14848 + i + 1) *
      refinedSplineSample (66556 - (14848 + i) + 1)) = 30835937809190617689639107118 := by
  have hc : boundaryPieceBlock 66556 14848 125 115 402 = 30835937809190617689639107118 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14972. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 53389259418119806529137448964 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14973 through 14975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (14973 + i + 1) *
      refinedSplineSample (66556 - (14973 + i) + 1)) = 924146425918413098240395448 := by
  have hc : boundaryPieceBlock 66556 14973 3 115 401 = 924146425918413098240395448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14975. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 54313405844038219627377844412 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14976 through 15100.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (14976 + i + 1) *
      refinedSplineSample (66556 - (14976 + i) + 1)) = 46984610583848679841465568267 := by
  have hc : boundaryPieceBlock 66556 14976 125 116 401 = 46984610583848679841465568267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15100. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 101298016427886899468843412679 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15101 through 15103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (15101 + i + 1) *
      refinedSplineSample (66556 - (15101 + i) + 1)) = 1340402114467701211588852152 := by
  have hc : boundaryPieceBlock 66556 15101 3 116 400 = 1340402114467701211588852152 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15103. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 102638418542354600680432264831 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15104 through 15228.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (15104 + i + 1) *
      refinedSplineSample (66556 - (15104 + i) + 1)) = 65410853167688256766228018907 := by
  have hc : boundaryPieceBlock 66556 15104 125 117 400 = 65410853167688256766228018907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15228. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 168049271710042857446660283738 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15229 through 15231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (15229 + i + 1) *
      refinedSplineSample (66556 - (15229 + i) + 1)) = 1806907044898891572068417636 := by
  have hc : boundaryPieceBlock 66556 15229 3 117 399 = 1806907044898891572068417636 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15231. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 169856178754941749018728701374 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15232 through 15356.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (15232 + i + 1) *
      refinedSplineSample (66556 - (15232 + i) + 1)) = 85698477298809873406551975333 := by
  have hc : boundaryPieceBlock 66556 15232 125 118 399 = 85698477298809873406551975333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15356. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 255554656053751622425280676707 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15357 through 15359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (15357 + i + 1) *
      refinedSplineSample (66556 - (15357 + i) + 1)) = 2311948557303741989884013378 := by
  have hc : boundaryPieceBlock 66556 15357 3 118 398 = 2311948557303741989884013378 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15359. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 257866604611055364415164690085 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15360 through 15484.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (15360 + i + 1) *
      refinedSplineSample (66556 - (15360 + i) + 1)) = 107294587284547839378995203664 := by
  have hc : boundaryPieceBlock 66556 15360 125 119 398 = 107294587284547839378995203664 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15484. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 365161191895603203794159893749 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15485 through 15487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (15485 + i + 1) *
      refinedSplineSample (66556 - (15485 + i) + 1)) = 2840732918607018959808785881 := by
  have hc : boundaryPieceBlock 66556 15485 3 119 397 = 2840732918607018959808785881 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15487. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 368001924814210222753968679630 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 14464 through 15487.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_224 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66556 - (14464 + i) + 1)) = 368001924814210222753968679630 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
