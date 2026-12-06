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
/-- Verify the signed convolution on indices 15488 through 15613.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 130634084876829128058222762608 := by
  have hc : boundaryPieceBlock 66557 15488 126 120 397 = 130634084876829128058222762608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15614 through 15615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (15614 + i + 1) *
      refinedSplineSample (66557 - (15614 + i) + 1)) = 2251500522491117374291738136 := by
  have hc : boundaryPieceBlock 66557 15614 2 120 396 = 2251500522491117374291738136 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15615. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 132885585399320245432514500744 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15616 through 15741.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (15616 + i + 1) *
      refinedSplineSample (66557 - (15616 + i) + 1)) = 152854302762132727135208941774 := by
  have hc : boundaryPieceBlock 66557 15616 126 121 396 = 152854302762132727135208941774 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15741. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 285739888161452972567723442518 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15742 through 15743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (15742 + i + 1) *
      refinedSplineSample (66557 - (15742 + i) + 1)) = 2598101207758904851116540398 := by
  have hc : boundaryPieceBlock 66557 15742 2 121 395 = 2598101207758904851116540398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15743. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 288337989369211877418839982916 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15744 through 15869.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (15744 + i + 1) *
      refinedSplineSample (66557 - (15744 + i) + 1)) = 173990745631823699664587025742 := by
  have hc : boundaryPieceBlock 66557 15744 126 122 395 = 173990745631823699664587025742 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15869. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 462328735001035577083427008658 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15870 through 15871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (15870 + i + 1) *
      refinedSplineSample (66557 - (15870 + i) + 1)) = 2919874802429556477194571294 := by
  have hc : boundaryPieceBlock 66557 15870 2 122 394 = 2919874802429556477194571294 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15871. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 465248609803465133560621579952 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15872 through 15997.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (15872 + i + 1) *
      refinedSplineSample (66557 - (15872 + i) + 1)) = 193064488554756432716106521245 := by
  have hc : boundaryPieceBlock 66557 15872 126 123 394 = 193064488554756432716106521245 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15997. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 658313098358221566276728101197 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 15998 through 15999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (15998 + i + 1) *
      refinedSplineSample (66557 - (15998 + i) + 1)) = 3200871498292688408520634206 := by
  have hc : boundaryPieceBlock 66557 15998 2 123 393 = 3200871498292688408520634206 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 15999. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 661513969856514254685248735403 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16000 through 16125.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (16000 + i + 1) *
      refinedSplineSample (66557 - (16000 + i) + 1)) = 209050690088460330644591571927 := by
  have hc : boundaryPieceBlock 66557 16000 126 124 393 = 209050690088460330644591571927 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16125. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 870564659944974585329840307330 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16126 through 16127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (16126 + i + 1) *
      refinedSplineSample (66557 - (16126 + i) + 1)) = 3424604764133057055340774338 := by
  have hc : boundaryPieceBlock 66557 16126 2 124 392 = 3424604764133057055340774338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16127. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 873989264709107642385181081668 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16128 through 16253.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (16128 + i + 1) *
      refinedSplineSample (66557 - (16128 + i) + 1)) = 220917142581943996124540599134 := by
  have hc : boundaryPieceBlock 66557 16128 126 125 392 = 220917142581943996124540599134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16253. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1094906407291051638509721680802 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16254 through 16255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (16254 + i + 1) *
      refinedSplineSample (66557 - (16254 + i) + 1)) = 3574869459914884312045873237 := by
  have hc : boundaryPieceBlock 66557 16254 2 125 391 = 3574869459914884312045873237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16255. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1098481276750966522821767554039 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16256 through 16381.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (16256 + i + 1) *
      refinedSplineSample (66557 - (16256 + i) + 1)) = 227651859466010813386960459086 := by
  have hc : boundaryPieceBlock 66557 16256 126 126 391 = 227651859466010813386960459086 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16381. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1326133136216977336208728013125 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16382 through 16383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (16382 + i + 1) *
      refinedSplineSample (66557 - (16382 + i) + 1)) = 3635796554472756413218876504 := by
  have hc : boundaryPieceBlock 66557 16382 2 126 390 = 3635796554472756413218876504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16383. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1329768932771450092621946889629 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16384 through 16509.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (16384 + i + 1) *
      refinedSplineSample (66557 - (16384 + i) + 1)) = 228280822220775125587905059153 := by
  have hc : boundaryPieceBlock 66557 16384 126 127 390 = 228280822220775125587905059153 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16509. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1558049754992225218209851948782 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16510 through 16511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (16510 + i + 1) *
      refinedSplineSample (66557 - (16510 + i) + 1)) = 3592450498984712791931049107 := by
  have hc : boundaryPieceBlock 66557 16510 2 127 389 = 3592450498984712791931049107 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 15488 through 16511. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1561642205491209931001782997889 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 15488 through 16511.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_240 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (15488 + i + 1) *
      refinedSplineSample (66557 - (15488 + i) + 1)) = 1561642205491209931001782997889 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
