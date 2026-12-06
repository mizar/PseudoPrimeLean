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
/-- Verify the signed convolution on indices 62592 through 62716.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -97802612781027671698832490 := by
  have hc : boundaryPieceBlock 66556 62592 125 488 29 = -97802612781027671698832490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62717 through 62719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (62717 + i + 1) *
      refinedSplineSample (66556 - (62717 + i) + 1)) = -2193844818454488962865772 := by
  have hc : boundaryPieceBlock 66556 62717 3 488 28 = -2193844818454488962865772 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62719. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -99996457599482160661698262 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62720 through 62844.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (62720 + i + 1) *
      refinedSplineSample (66556 - (62720 + i) + 1)) = -80618203196217239823879429 := by
  have hc : boundaryPieceBlock 66556 62720 125 489 28 = -80618203196217239823879429 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62844. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -180614660795699400485577691 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62845 through 62847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (62845 + i + 1) *
      refinedSplineSample (66556 - (62845 + i) + 1)) = -1640611401699842139144270 := by
  have hc : boundaryPieceBlock 66556 62845 3 489 27 = -1640611401699842139144270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62847. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -182255272197399242624721961 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62848 through 62972.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (62848 + i + 1) *
      refinedSplineSample (66556 - (62848 + i) + 1)) = -54281088745941379016553054 := by
  have hc : boundaryPieceBlock 66556 62848 125 490 27 = -54281088745941379016553054 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62972. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -236536360943340621641275015 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62973 through 62975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (62973 + i + 1) *
      refinedSplineSample (66556 - (62973 + i) + 1)) = -959844670126885372508085 := by
  have hc : boundaryPieceBlock 66556 62973 3 490 26 = -959844670126885372508085 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62975. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -237496205613467507013783100 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62976 through 63100.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (62976 + i + 1) *
      refinedSplineSample (66556 - (62976 + i) + 1)) = -26845244586381362173614431 := by
  have hc : boundaryPieceBlock 66556 62976 125 491 26 = -26845244586381362173614431 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63100. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -264341450199848869187397531 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63101 through 63103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (63101 + i + 1) *
      refinedSplineSample (66556 - (63101 + i) + 1)) = -340849020370038533183915 := by
  have hc : boundaryPieceBlock 66556 63101 3 491 25 = -340849020370038533183915 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63103. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -264682299220218907720581446 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63104 through 63228.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (63104 + i + 1) *
      refinedSplineSample (66556 - (63104 + i) + 1)) = -2701116086499244529231633 := by
  have hc : boundaryPieceBlock 66556 63104 125 492 25 = -2701116086499244529231633 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63228. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -267383415306718152249813079 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63229 through 63231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (63229 + i + 1) *
      refinedSplineSample (66556 - (63229 + i) + 1)) = 198173895998543534256048 := by
  have hc : boundaryPieceBlock 66556 63229 3 492 24 = 198173895998543534256048 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63231. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -267185241410719608715557031 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63232 through 63356.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (63232 + i + 1) *
      refinedSplineSample (66556 - (63232 + i) + 1)) = 18312900907046068578560989 := by
  have hc : boundaryPieceBlock 66556 63232 125 493 24 = 18312900907046068578560989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63356. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -248872340503673540136996042 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63357 through 63359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (63357 + i + 1) *
      refinedSplineSample (66556 - (63357 + i) + 1)) = 661829149076748413798680 := by
  have hc : boundaryPieceBlock 66556 63357 3 493 23 = 661829149076748413798680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63359. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -248210511354596791723197362 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63360 through 63484.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (63360 + i + 1) *
      refinedSplineSample (66556 - (63360 + i) + 1)) = 34555384289364757440218865 := by
  have hc : boundaryPieceBlock 66556 63360 125 494 23 = 34555384289364757440218865 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63484. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -213655127065232034282978497 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63485 through 63487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (63485 + i + 1) *
      refinedSplineSample (66556 - (63485 + i) + 1)) = 985188586187998005836786 := by
  have hc : boundaryPieceBlock 66556 63485 3 494 22 = 985188586187998005836786 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63487. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -212669938479044036277141711 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63488 through 63612.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (63488 + i + 1) *
      refinedSplineSample (66556 - (63488 + i) + 1)) = 47912196248966731865850362 := by
  have hc : boundaryPieceBlock 66556 63488 125 495 22 = 47912196248966731865850362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63612. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -164757742230077304411291349 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63613 through 63615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (63613 + i + 1) *
      refinedSplineSample (66556 - (63613 + i) + 1)) = 1302704477678350020708470 := by
  have hc : boundaryPieceBlock 66556 63613 3 495 21 = 1302704477678350020708470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63615. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -163455037752398954390582879 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66556 - (62592 + i) + 1)) = -163455037752398954390582879 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
