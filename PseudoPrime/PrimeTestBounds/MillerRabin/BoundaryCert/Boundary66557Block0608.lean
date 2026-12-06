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
/-- Verify the signed convolution on indices 39040 through 39165.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 62535000741353039058195352991885 := by
  have hc : boundaryPieceBlock 66557 39040 126 304 213 = 62535000741353039058195352991885 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39166 through 39167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (39166 + i + 1) *
      refinedSplineSample (66557 - (39166 + i) + 1)) = 982832626931207045359263746807 := by
  have hc : boundaryPieceBlock 66557 39166 2 304 212 = 982832626931207045359263746807 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39167. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 63517833368284246103554616738692 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39168 through 39293.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (39168 + i + 1) *
      refinedSplineSample (66557 - (39168 + i) + 1)) = 61295520843651722185024965052334 := by
  have hc : boundaryPieceBlock 66557 39168 126 305 212 = 61295520843651722185024965052334 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39293. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 124813354211935968288579581791026 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39294 through 39295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (39294 + i + 1) *
      refinedSplineSample (66557 - (39294 + i) + 1)) = 963005219119953308769702177647 := by
  have hc : boundaryPieceBlock 66557 39294 2 305 211 = 963005219119953308769702177647 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39295. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 125776359431055921597349283968673 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39296 through 39421.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (39296 + i + 1) *
      refinedSplineSample (66557 - (39296 + i) + 1)) = 60036799043201320590517481940834 := by
  have hc : boundaryPieceBlock 66557 39296 126 306 211 = 60036799043201320590517481940834 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39421. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 185813158474257242187866765909507 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39422 through 39423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (39422 + i + 1) *
      refinedSplineSample (66557 - (39422 + i) + 1)) = 942873568494722621288818896128 := by
  have hc : boundaryPieceBlock 66557 39422 2 306 210 = 942873568494722621288818896128 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39423. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 186756032042751964809155584805635 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39424 through 39549.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (39424 + i + 1) *
      refinedSplineSample (66557 - (39424 + i) + 1)) = 58758970886009810893537257776861 := by
  have hc : boundaryPieceBlock 66557 39424 126 307 210 = 58758970886009810893537257776861 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39549. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 245515002928761775702692842582496 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39550 through 39551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (39550 + i + 1) *
      refinedSplineSample (66557 - (39550 + i) + 1)) = 922439619957289412767387152208 := by
  have hc : boundaryPieceBlock 66557 39550 2 307 209 = 922439619957289412767387152208 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39551. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 246437442548719065115460229734704 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39552 through 39677.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (39552 + i + 1) *
      refinedSplineSample (66557 - (39552 + i) + 1)) = 57462170858009047733264910750943 := by
  have hc : boundaryPieceBlock 66557 39552 126 308 209 = 57462170858009047733264910750943 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39677. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 303899613406728112848725140485647 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39678 through 39679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (39678 + i + 1) *
      refinedSplineSample (66557 - (39678 + i) + 1)) = 901705869583446973315490368634 := by
  have hc : boundaryPieceBlock 66557 39678 2 308 208 = 901705869583446973315490368634 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39679. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 304801319276311559822040630854281 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39680 through 39805.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (39680 + i + 1) *
      refinedSplineSample (66557 - (39680 + i) + 1)) = 56146603800656165244934391848469 := by
  have hc : boundaryPieceBlock 66557 39680 126 309 208 = 56146603800656165244934391848469 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39805. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 360947923076967725066975022702750 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39806 through 39807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (39806 + i + 1) *
      refinedSplineSample (66557 - (39806 + i) + 1)) = 880676387327736600448072231428 := by
  have hc : boundaryPieceBlock 66557 39806 2 309 207 = 880676387327736600448072231428 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39807. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 361828599464295461667423094934178 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39808 through 39933.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (39808 + i + 1) *
      refinedSplineSample (66557 - (39808 + i) + 1)) = 54812572730718590878886802949400 := by
  have hc : boundaryPieceBlock 66557 39808 126 310 207 = 54812572730718590878886802949400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39933. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 416641172195014052546309897883578 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39934 through 39935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (39934 + i + 1) *
      refinedSplineSample (66557 - (39934 + i) + 1)) = 859356529443271318277875130203 := by
  have hc : boundaryPieceBlock 66557 39934 2 310 206 = 859356529443271318277875130203 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39935. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 417500528724457323864587773013781 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39936 through 40061.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (39936 + i + 1) *
      refinedSplineSample (66557 - (39936 + i) + 1)) = 53460394821668120928066665062599 := by
  have hc : boundaryPieceBlock 66557 39936 126 311 206 = 53460394821668120928066665062599 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40061. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 470960923546125444792654438076380 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40062 through 40063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (40062 + i + 1) *
      refinedSplineSample (66557 - (40062 + i) + 1)) = 837751065820481029685083968937 := by
  have hc : boundaryPieceBlock 66557 40062 2 311 205 = 837751065820481029685083968937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40063. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 471798674611945925822339522045317 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66557 - (39040 + i) + 1)) = 471798674611945925822339522045317 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
