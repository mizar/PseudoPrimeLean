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
/-- Verify the signed convolution on indices 62592 through 62718.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -99432907817873480605155188 := by
  have hc : boundaryPieceBlock 66558 62592 127 488 29 = -99432907817873480605155188 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62719 through 62719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (62719 + i + 1) *
      refinedSplineSample (66558 - (62719 + i) + 1)) = -732347181151663019850724 := by
  have hc : boundaryPieceBlock 66558 62719 1 488 28 = -732347181151663019850724 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62719. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -100165254999025143625005912 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62720 through 62846.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (62720 + i + 1) *
      refinedSplineSample (66558 - (62720 + i) + 1)) = -82071614103721525684126715 := by
  have hc : boundaryPieceBlock 66558 62720 127 489 28 = -82071614103721525684126715 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62846. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -182236869102746669309132627 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62847 through 62847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (62847 + i + 1) *
      refinedSplineSample (66558 - (62847 + i) + 1)) = -548507697883976979167940 := by
  have hc : boundaryPieceBlock 66558 62847 1 489 27 = -548507697883976979167940 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62847. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -182785376800630646288300567 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62848 through 62974.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (62848 + i + 1) *
      refinedSplineSample (66558 - (62848 + i) + 1)) = -55367731620198292406692343 := by
  have hc : boundaryPieceBlock 66558 62848 127 490 27 = -55367731620198292406692343 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62974. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -238153108420828938694992910 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62975 through 62975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (62975 + i + 1) *
      refinedSplineSample (66558 - (62975 + i) + 1)) = -321617095684935297601940 := by
  have hc : boundaryPieceBlock 66558 62975 1 490 26 = -321617095684935297601940 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 62975. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -238474725516513873992594850 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62976 through 63102.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (62976 + i + 1) *
      refinedSplineSample (66558 - (62976 + i) + 1)) = -27480756960290570214524099 := by
  have hc : boundaryPieceBlock 66558 62976 127 491 26 = -27480756960290570214524099 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63102. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -265955482476804444207118949 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63103 through 63103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (63103 + i + 1) *
      refinedSplineSample (66558 - (63103 + i) + 1)) = -115110423828251210552050 := by
  have hc : boundaryPieceBlock 66558 63103 1 491 25 = -115110423828251210552050 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63103. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -266070592900632695417670999 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63104 through 63230.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (63104 + i + 1) *
      refinedSplineSample (66558 - (63104 + i) + 1)) = -2926557631505500163101516 := by
  have hc : boundaryPieceBlock 66558 63104 127 492 25 = -2926557631505500163101516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63230. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -268997150532138195580772515 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63231 through 63231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (63231 + i + 1) *
      refinedSplineSample (66558 - (63231 + i) + 1)) = 64715409115634625769328 := by
  have hc : boundaryPieceBlock 66558 63231 1 492 24 = 64715409115634625769328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63231. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -268932435123022560955003187 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63232 through 63358.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (63232 + i + 1) *
      refinedSplineSample (66558 - (63232 + i) + 1)) = 18444551765537476101714993 := by
  have hc : boundaryPieceBlock 66558 63232 127 493 24 = 18444551765537476101714993 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63358. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -250487883357485084853288194 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63359 through 63359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (63359 + i + 1) *
      refinedSplineSample (66558 - (63359 + i) + 1)) = 219624642349148129369955 := by
  have hc : boundaryPieceBlock 66558 63359 1 493 23 = 219624642349148129369955 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63359. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -250268258715135936723918239 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63360 through 63486.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (63360 + i + 1) *
      refinedSplineSample (66558 - (63360 + i) + 1)) = 34994149792297781706495106 := by
  have hc : boundaryPieceBlock 66558 63360 127 494 23 = 34994149792297781706495106 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63486. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -215274108922838155017423133 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63487 through 63487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (63487 + i + 1) *
      refinedSplineSample (66558 - (63487 + i) + 1)) = 327474066673547754805710 := by
  have hc : boundaryPieceBlock 66558 63487 1 494 22 = 327474066673547754805710 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63487. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -214946634856164607262617423 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63488 through 63614.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (63488 + i + 1) *
      refinedSplineSample (66558 - (63488 + i) + 1)) = 48565135876638931152192717 := by
  have hc : boundaryPieceBlock 66558 63488 127 495 22 = 48565135876638931152192717 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63614. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -166381498979525676110424706 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63615 through 63615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (63615 + i + 1) *
      refinedSplineSample (66558 - (63615 + i) + 1)) = 433512701296987750911384 := by
  have hc : boundaryPieceBlock 66558 63615 1 495 21 = 433512701296987750911384 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 62592 through 63615. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -165947986278228688359513322 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 62592 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_976 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66558 - (62592 + i) + 1)) = -165947986278228688359513322 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
