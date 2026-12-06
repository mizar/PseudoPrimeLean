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
/-- Verify the signed convolution on indices 62592 through 62717.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -98617590996533613941646285 := by
  have hc : boundaryPieceBlock 66557 62592 126 488 29 = -98617590996533613941646285 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62718 through 62719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (62718 + i + 1) *
      refinedSplineSample (66557 - (62718 + i) + 1)) = -1463630773840422194932479 := by
  have hc : boundaryPieceBlock 66557 62718 2 488 28 = -1463630773840422194932479 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62719. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -100081221770374036136578764 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62720 through 62845.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (62720 + i + 1) *
      refinedSplineSample (66557 - (62720 + i) + 1)) = -81344373777176717235553792 := by
  have hc : boundaryPieceBlock 66557 62720 126 489 28 = -81344373777176717235553792 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62845. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -181425595547550753372132556 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62846 through 62847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (62846 + i + 1) *
      refinedSplineSample (66557 - (62846 + i) + 1)) = -1095379109777325307577949 := by
  have hc : boundaryPieceBlock 66557 62846 2 489 27 = -1095379109777325307577949 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62847. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -182520974657328078679710505 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62848 through 62973.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (62848 + i + 1) *
      refinedSplineSample (66557 - (62848 + i) + 1)) = -54823590556397779839656545 := by
  have hc : boundaryPieceBlock 66557 62848 126 490 27 = -54823590556397779839656545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62973. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -237344565213725858519367050 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62974 through 62975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (62974 + i + 1) *
      refinedSplineSample (66557 - (62974 + i) + 1)) = -641564986871914710934791 := by
  have hc : boundaryPieceBlock 66557 62974 2 490 26 = -641564986871914710934791 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62975. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -237986130200597773230301841 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62976 through 63101.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (62976 + i + 1) *
      refinedSplineSample (66557 - (62976 + i) + 1)) = -27162166636220889285607412 := by
  have hc : boundaryPieceBlock 66557 62976 126 491 26 = -27162166636220889285607412 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63101. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -265148296836818662515909253 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63102 through 63103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (63102 + i + 1) *
      refinedSplineSample (66557 - (63102 + i) + 1)) = -228726294684776164426488 := by
  have hc : boundaryPieceBlock 66557 63102 2 491 25 = -228726294684776164426488 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63103. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -265377023131503438680335741 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63104 through 63229.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (63104 + i + 1) *
      refinedSplineSample (66557 - (63104 + i) + 1)) = -2813090282791294526817208 := by
  have hc : boundaryPieceBlock 66557 63104 126 492 25 = -2813090282791294526817208 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63229. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -268190113414294733207152949 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63230 through 63231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (63230 + i + 1) *
      refinedSplineSample (66557 - (63230 + i) + 1)) = 130773820283574072502212 := by
  have hc : boundaryPieceBlock 66557 63230 2 492 24 = 130773820283574072502212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63231. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -268059339594011159134650737 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63232 through 63357.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (63232 + i + 1) *
      refinedSplineSample (66557 - (63232 + i) + 1)) = 18379397146499960905680527 := by
  have hc : boundaryPieceBlock 66557 63232 126 493 24 = 18379397146499960905680527 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63357. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -249679942447511198228970210 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63358 through 63359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (63358 + i + 1) *
      refinedSplineSample (66557 - (63358 + i) + 1)) = 440235258802134099598131 := by
  have hc : boundaryPieceBlock 66557 63358 2 493 23 = 440235258802134099598131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63359. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -249239707188709064129372079 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63360 through 63485.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (63360 + i + 1) *
      refinedSplineSample (66557 - (63360 + i) + 1)) = 34775258635765325436503579 := by
  have hc : boundaryPieceBlock 66557 63360 126 494 23 = 34775258635765325436503579 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63485. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -214464448552943738692868500 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63486 through 63487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (63486 + i + 1) *
      refinedSplineSample (66557 - (63486 + i) + 1)) = 655870264997850561206401 := by
  have hc : boundaryPieceBlock 66557 63486 2 494 22 = 655870264997850561206401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63487. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -213808578287945888131662099 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63488 through 63613.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (63488 + i + 1) *
      refinedSplineSample (66557 - (63488 + i) + 1)) = 48239127065954729029736416 := by
  have hc : boundaryPieceBlock 66557 63488 126 495 22 = 48239127065954729029736416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63613. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -165569451221991159101925683 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63614 through 63615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (63614 + i + 1) *
      refinedSplineSample (66557 - (63614 + i) + 1)) = 867748369053145261423236 := by
  have hc : boundaryPieceBlock 66557 63614 2 495 21 = 867748369053145261423236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63615. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -164701702852938013840502447 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66557 - (62592 + i) + 1)) = -164701702852938013840502447 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
