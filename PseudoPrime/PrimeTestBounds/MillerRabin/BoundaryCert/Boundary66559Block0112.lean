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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14464 through 14591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = -1848107907371989618545032103 := by
  have hc : boundaryPieceBlock 66559 14464 128 112 405 = -1848107907371989618545032103 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14592 through 14719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (14592 + i + 1) *
      refinedSplineSample (66559 - (14592 + i) + 1)) = 6596868524959093012158853886 := by
  have hc : boundaryPieceBlock 66559 14592 128 113 404 = 6596868524959093012158853886 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14719. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 4748760617587103393613821783 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14720 through 14847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (14720 + i + 1) *
      refinedSplineSample (66559 - (14720 + i) + 1)) = 17801259942011852982475176759 := by
  have hc : boundaryPieceBlock 66559 14720 128 114 403 = 17801259942011852982475176759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14847. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 22550020559598956376088998542 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14848 through 14975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (14848 + i + 1) *
      refinedSplineSample (66559 - (14848 + i) + 1)) = 31755438418702403485886878197 := by
  have hc : boundaryPieceBlock 66559 14848 128 115 402 = 31755438418702403485886878197 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 14975. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 54305458978301359861975876739 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14976 through 15103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (14976 + i + 1) *
      refinedSplineSample (66559 - (14976 + i) + 1)) = 48317948334701726484676095505 := by
  have hc : boundaryPieceBlock 66559 14976 128 116 401 = 48317948334701726484676095505 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15103. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 102623407313003086346651972244 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15104 through 15231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (15104 + i + 1) *
      refinedSplineSample (66559 - (15104 + i) + 1)) = 67207941095322226717509287042 := by
  have hc : boundaryPieceBlock 66559 15104 128 117 400 = 67207941095322226717509287042 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15231. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 169831348408325313064161259286 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15232 through 15359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (15232 + i + 1) *
      refinedSplineSample (66559 - (15232 + i) + 1)) = 87997579345780599418080967142 := by
  have hc : boundaryPieceBlock 66559 15232 128 118 399 = 87997579345780599418080967142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15359. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 257828927754105912482242226428 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15360 through 15487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (15360 + i + 1) *
      refinedSplineSample (66559 - (15360 + i) + 1)) = 110119257228381221407659763904 := by
  have hc : boundaryPieceBlock 66559 15360 128 119 398 = 110119257228381221407659763904 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15487. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 367948184982487133889901990332 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15488 through 15615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66559 - (15488 + i) + 1)) = 132872674870980290018401358281 := by
  have hc : boundaryPieceBlock 66559 15488 128 120 397 = 132872674870980290018401358281 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15615. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 500820859853467423908303348613 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15616 through 15743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (15616 + i + 1) *
      refinedSplineSample (66559 - (15616 + i) + 1)) = 155437312864778958692928993514 := by
  have hc : boundaryPieceBlock 66559 15616 128 121 396 = 155437312864778958692928993514 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15743. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 656258172718246382601232342127 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15744 through 15871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (15744 + i + 1) *
      refinedSplineSample (66559 - (15744 + i) + 1)) = 176893458700707552191452012429 := by
  have hc : boundaryPieceBlock 66559 15744 128 122 395 = 176893458700707552191452012429 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15871. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 833151631418953934792684354556 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15872 through 15999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (15872 + i + 1) *
      refinedSplineSample (66559 - (15872 + i) + 1)) = 196246332803336402685324282864 := by
  have hc : boundaryPieceBlock 66559 15872 128 123 394 = 196246332803336402685324282864 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 15999. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1029397964222290337478008637420 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16000 through 16127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (16000 + i + 1) *
      refinedSplineSample (66559 - (16000 + i) + 1)) = 212454706455689214376607758235 := by
  have hc : boundaryPieceBlock 66559 16000 128 124 393 = 212454706455689214376607758235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 16127. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1241852670677979551854616395655 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16128 through 16255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (16128 + i + 1) *
      refinedSplineSample (66559 - (16128 + i) + 1)) = 224470266630199836223943992485 := by
  have hc : boundaryPieceBlock 66559 16128 128 125 392 = 224470266630199836223943992485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 16255. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1466322937308179388078560388140 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16256 through 16383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (16256 + i + 1) *
      refinedSplineSample (66559 - (16256 + i) + 1)) = 231265255605435822229643336244 := by
  have hc : boundaryPieceBlock 66559 16256 128 126 391 = 231265255605435822229643336244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 16383. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1697588192913615210308203724384 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16384 through 16511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (16384 + i + 1) *
      refinedSplineSample (66559 - (16384 + i) + 1)) = 231850813841736425795405629512 := by
  have hc : boundaryPieceBlock 66559 16384 128 127 390 = 231850813841736425795405629512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 14464 through 16511. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1929439006755351636103609353896 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 14464 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_112 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (14464 + i + 1) *
      refinedSplineSample (66559 - (14464 + i) + 1)) = 1929439006755351636103609353896 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
