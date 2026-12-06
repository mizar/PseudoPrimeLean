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
/-- Verify the signed convolution on indices 22656 through 22781.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 11369383491135415957677797005529 := by
  have hc : boundaryPieceBlock 66557 22656 126 176 341 = 11369383491135415957677797005529 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22782 through 22783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (22782 + i + 1) *
      refinedSplineSample (66557 - (22782 + i) + 1)) = 189224224984063630890051808563 := by
  have hc : boundaryPieceBlock 66557 22782 2 176 340 = 189224224984063630890051808563 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22783. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 11558607716119479588567848814092 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22784 through 22909.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (22784 + i + 1) *
      refinedSplineSample (66557 - (22784 + i) + 1)) = 12487429672525009954857776881972 := by
  have hc : boundaryPieceBlock 66557 22784 126 177 340 = 12487429672525009954857776881972 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22909. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 24046037388644489543425625696064 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22910 through 22911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (22910 + i + 1) *
      refinedSplineSample (66557 - (22910 + i) + 1)) = 207317977613677963464370835794 := by
  have hc : boundaryPieceBlock 66557 22910 2 177 339 = 207317977613677963464370835794 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 22911. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 24253355366258167506889996531858 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22912 through 23037.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (22912 + i + 1) *
      refinedSplineSample (66557 - (22912 + i) + 1)) = 13648601071940692593013915870111 := by
  have hc : boundaryPieceBlock 66557 22912 126 178 339 = 13648601071940692593013915870111 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23037. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 37901956438198860099903912401969 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23038 through 23039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (23038 + i + 1) *
      refinedSplineSample (66557 - (23038 + i) + 1)) = 226081706588052169285710525701 := by
  have hc : boundaryPieceBlock 66557 23038 2 178 338 = 226081706588052169285710525701 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23039. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 38128038144786912269189622927670 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23040 through 23165.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (23040 + i + 1) *
      refinedSplineSample (66557 - (23040 + i) + 1)) = 14850997947945794871526836512106 := by
  have hc : boundaryPieceBlock 66557 23040 126 179 338 = 14850997947945794871526836512106 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23165. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 52979036092732707140716459439776 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23166 through 23167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (23166 + i + 1) *
      refinedSplineSample (66557 - (23166 + i) + 1)) = 245483660423629058291852939873 := by
  have hc : boundaryPieceBlock 66557 23166 2 179 337 = 245483660423629058291852939873 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23167. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 53224519753156336199008312379649 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23168 through 23293.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (23168 + i + 1) *
      refinedSplineSample (66557 - (23168 + i) + 1)) = 16092517769278391904640762521643 := by
  have hc : boundaryPieceBlock 66557 23168 126 180 337 = 16092517769278391904640762521643 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23293. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 69317037522434728103649074901292 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23294 through 23295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (23294 + i + 1) *
      refinedSplineSample (66557 - (23294 + i) + 1)) = 265488870581551154973881611388 := by
  have hc : boundaryPieceBlock 66557 23294 2 180 336 = 265488870581551154973881611388 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23295. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 69582526393016279258622956512680 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23296 through 23421.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (23296 + i + 1) *
      refinedSplineSample (66557 - (23296 + i) + 1)) = 17370864377082109620309311054825 := by
  have hc : boundaryPieceBlock 66557 23296 126 181 336 = 17370864377082109620309311054825 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23421. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 86953390770098388878932267567505 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23422 through 23423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (23422 + i + 1) *
      refinedSplineSample (66557 - (23422 + i) + 1)) = 286059487557867216039667443778 := by
  have hc : boundaryPieceBlock 66557 23422 2 181 335 = 286059487557867216039667443778 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23423. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 87239450257656256094971935011283 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23424 through 23549.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (23424 + i + 1) *
      refinedSplineSample (66557 - (23424 + i) + 1)) = 18683578263001098936268738552362 := by
  have hc : boundaryPieceBlock 66557 23424 126 182 335 = 18683578263001098936268738552362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23549. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 105923028520657355031240673563645 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23550 through 23551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (23550 + i + 1) *
      refinedSplineSample (66557 - (23550 + i) + 1)) = 307155340817475030431983934415 := by
  have hc : boundaryPieceBlock 66557 23550 2 182 334 = 307155340817475030431983934415 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23551. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 106230183861474830061672657498060 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23552 through 23677.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (23552 + i + 1) *
      refinedSplineSample (66557 - (23552 + i) + 1)) = 20028058618987897398398939280116 := by
  have hc : boundaryPieceBlock 66557 23552 126 183 334 = 20028058618987897398398939280116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23677. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 126258242480462727460071596778176 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 23678 through 23679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (23678 + i + 1) *
      refinedSplineSample (66557 - (23678 + i) + 1)) = 328734065996236774815585055452 := by
  have hc : boundaryPieceBlock 66557 23678 2 183 333 = 328734065996236774815585055452 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 22656 through 23679. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 126586976546458964234887181833628 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 22656 through 23679.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_352 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (22656 + i + 1) *
      refinedSplineSample (66557 - (22656 + i) + 1)) = 126586976546458964234887181833628 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
