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
/-- Verify the signed convolution on indices 30848 through 30973.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 87769985329902616715157641485578 := by
  have hc : boundaryPieceBlock 66557 30848 126 240 277 = 87769985329902616715157641485578 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30974 through 30975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (30974 + i + 1) *
      refinedSplineSample (66557 - (30974 + i) + 1)) = 1397794423070796113737574580663 := by
  have hc : boundaryPieceBlock 66557 30974 2 240 276 = 1397794423070796113737574580663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 30975. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 89167779752973412828895216066241 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 30976 through 31101.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (30976 + i + 1) *
      refinedSplineSample (66557 - (30976 + i) + 1)) = 88342135398622381342180720747795 := by
  have hc : boundaryPieceBlock 66557 30976 126 241 276 = 88342135398622381342180720747795 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31101. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 177509915151595794171075936814036 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31102 through 31103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (31102 + i + 1) *
      refinedSplineSample (66557 - (31102 + i) + 1)) = 1406636364345472861204392275080 := by
  have hc : boundaryPieceBlock 66557 31102 2 241 275 = 1406636364345472861204392275080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31103. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 178916551515941267032280329089116 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31104 through 31229.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (31104 + i + 1) *
      refinedSplineSample (66557 - (31104 + i) + 1)) = 88883972152422577867394294794341 := by
  have hc : boundaryPieceBlock 66557 31104 126 242 275 = 88883972152422577867394294794341 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31229. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 267800523668363844899674623883457 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31230 through 31231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (31230 + i + 1) *
      refinedSplineSample (66557 - (31230 + i) + 1)) = 1414994819501655436756869096262 := by
  have hc : boundaryPieceBlock 66557 31230 2 242 274 = 1414994819501655436756869096262 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31231. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 269215518487865500336431492979719 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31232 through 31357.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (31232 + i + 1) *
      refinedSplineSample (66557 - (31232 + i) + 1)) = 89395208581510134398034408571562 := by
  have hc : boundaryPieceBlock 66557 31232 126 243 274 = 89395208581510134398034408571562 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31357. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 358610727069375634734465901551281 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31358 through 31359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (31358 + i + 1) *
      refinedSplineSample (66557 - (31358 + i) + 1)) = 1422865411149341524511089562794 := by
  have hc : boundaryPieceBlock 66557 31358 2 243 273 = 1422865411149341524511089562794 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31359. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 360033592480524976258976991114075 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31360 through 31485.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (31360 + i + 1) *
      refinedSplineSample (66557 - (31360 + i) + 1)) = 89875591184907584274407297563860 := by
  have hc : boundaryPieceBlock 66557 31360 126 244 273 = 89875591184907584274407297563860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31485. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 449909183665432560533384288677935 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31486 through 31487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (31486 + i + 1) *
      refinedSplineSample (66557 - (31486 + i) + 1)) = 1430244464285564188172424867998 := by
  have hc : boundaryPieceBlock 66557 31486 2 244 272 = 1430244464285564188172424867998 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31487. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 451339428129718124721556713545933 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31488 through 31613.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (31488 + i + 1) *
      refinedSplineSample (66557 - (31488 + i) + 1)) = 90324899464200625260736309164485 := by
  have hc : boundaryPieceBlock 66557 31488 126 245 272 = 90324899464200625260736309164485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31613. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 541664327593918749982293022710418 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31614 through 31615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (31614 + i + 1) *
      refinedSplineSample (66557 - (31614 + i) + 1)) = 1437128600379690373602041040236 := by
  have hc : boundaryPieceBlock 66557 31614 2 245 271 = 1437128600379690373602041040236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31615. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 543101456194298440355895063750654 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31616 through 31741.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (31616 + i + 1) *
      refinedSplineSample (66557 - (31616 + i) + 1)) = 90742922016236432492601125019820 := by
  have hc : boundaryPieceBlock 66557 31616 126 246 271 = 90742922016236432492601125019820 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31741. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 633844378210534872848496188770474 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31742 through 31743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (31742 + i + 1) *
      refinedSplineSample (66557 - (31742 + i) + 1)) = 1443514511001666283061315632444 := by
  have hc : boundaryPieceBlock 66557 31742 2 246 270 = 1443514511001666283061315632444 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31743. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 635287892721536539131557504402918 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31744 through 31869.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (31744 + i + 1) *
      refinedSplineSample (66557 - (31744 + i) + 1)) = 91129467763074432315481577293930 := by
  have hc : boundaryPieceBlock 66557 31744 126 247 270 = 91129467763074432315481577293930 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31869. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 726417360484610971447039081696848 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 31870 through 31871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (31870 + i + 1) *
      refinedSplineSample (66557 - (31870 + i) + 1)) = 1449399477661297017722528093010 := by
  have hc : boundaryPieceBlock 66557 31870 2 247 269 = 1449399477661297017722528093010 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 30848 through 31871. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 727866759962272268464761609789858 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 30848 through 31871.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_480 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (30848 + i + 1) *
      refinedSplineSample (66557 - (30848 + i) + 1)) = 727866759962272268464761609789858 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
