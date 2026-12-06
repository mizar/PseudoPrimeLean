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
/-- Verify the signed convolution on indices 50304 through 50428.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 219140958775970075993382940837 := by
  have hc : boundaryPieceBlock 66556 50304 125 392 125 = 219140958775970075993382940837 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50429 through 50431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (50429 + i + 1) *
      refinedSplineSample (66556 - (50429 + i) + 1)) = 5136041991920619815834796368 := by
  have hc : boundaryPieceBlock 66556 50429 3 392 124 = 5136041991920619815834796368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50431. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 224277000767890695809217737205 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50432 through 50556.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (50432 + i + 1) *
      refinedSplineSample (66556 - (50432 + i) + 1)) = 207349547755865689259157631349 := by
  have hc : boundaryPieceBlock 66556 50432 125 393 124 = 207349547755865689259157631349 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50556. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 431626548523756385068375368554 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50557 through 50559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (50557 + i + 1) *
      refinedSplineSample (66556 - (50557 + i) + 1)) = 4800043119614816143657579986 := by
  have hc : boundaryPieceBlock 66556 50557 3 393 123 = 4800043119614816143657579986 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50559. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 436426591643371201212032948540 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50560 through 50684.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (50560 + i + 1) *
      refinedSplineSample (66556 - (50560 + i) + 1)) = 191474831186069942792287770491 := by
  have hc : boundaryPieceBlock 66556 50560 125 394 123 = 191474831186069942792287770491 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50684. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 627901422829441144004320719031 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50685 through 50687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (50685 + i + 1) *
      refinedSplineSample (66556 - (50685 + i) + 1)) = 4378241561973641811074926668 := by
  have hc : boundaryPieceBlock 66556 50685 3 394 122 = 4378241561973641811074926668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50687. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 632279664391414785815395645699 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50688 through 50812.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (50688 + i + 1) *
      refinedSplineSample (66556 - (50688 + i) + 1)) = 172540960294231377777626999905 := by
  have hc : boundaryPieceBlock 66556 50688 125 395 122 = 172540960294231377777626999905 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50812. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 804820624685646163593022645604 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50813 through 50815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (50813 + i + 1) *
      refinedSplineSample (66556 - (50813 + i) + 1)) = 3895367057680316036846458281 := by
  have hc : boundaryPieceBlock 66556 50813 3 395 121 = 3895367057680316036846458281 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50815. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 808715991743326479629869103885 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50816 through 50940.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (50816 + i + 1) *
      refinedSplineSample (66556 - (50816 + i) + 1)) = 151564582946420756177251620804 := by
  have hc : boundaryPieceBlock 66556 50816 125 396 121 = 151564582946420756177251620804 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50940. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 960280574689747235807120724689 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50941 through 50943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (50941 + i + 1) *
      refinedSplineSample (66556 - (50941 + i) + 1)) = 3375341423023218881630004126 := by
  have hc : boundaryPieceBlock 66556 50941 3 396 120 = 3375341423023218881630004126 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50943. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 963655916112770454688750728815 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50944 through 51068.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (50944 + i + 1) *
      refinedSplineSample (66556 - (50944 + i) + 1)) = 129516699649594137207123621196 := by
  have hc : boundaryPieceBlock 66556 50944 125 397 120 = 129516699649594137207123621196 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51068. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1093172615762364591895874350011 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51069 through 51071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (51069 + i + 1) *
      refinedSplineSample (66556 - (51069 + i) + 1)) = 2840732918607018959808785881 := by
  have hc : boundaryPieceBlock 66556 51069 3 397 119 = 2840732918607018959808785881 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51071. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1096013348680971610855683135892 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51072 through 51196.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (51072 + i + 1) *
      refinedSplineSample (66556 - (51072 + i) + 1)) = 107294587284547839378995203664 := by
  have hc : boundaryPieceBlock 66556 51072 125 398 119 = 107294587284547839378995203664 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51196. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1203307935965519450234678339556 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51197 through 51199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (51197 + i + 1) *
      refinedSplineSample (66556 - (51197 + i) + 1)) = 2311948557303741989884013378 := by
  have hc : boundaryPieceBlock 66556 51197 3 398 118 = 2311948557303741989884013378 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51199. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1205619884522823192224562352934 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51200 through 51324.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (51200 + i + 1) *
      refinedSplineSample (66556 - (51200 + i) + 1)) = 85698477298809873406551975333 := by
  have hc : boundaryPieceBlock 66556 51200 125 399 118 = 85698477298809873406551975333 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51324. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1291318361821633065631114328267 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51325 through 51327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (51325 + i + 1) *
      refinedSplineSample (66556 - (51325 + i) + 1)) = 1806907044898891572068417636 := by
  have hc : boundaryPieceBlock 66556 51325 3 399 117 = 1806907044898891572068417636 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51327. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1293125268866531957203182745903 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66556 - (50304 + i) + 1)) = 1293125268866531957203182745903 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
