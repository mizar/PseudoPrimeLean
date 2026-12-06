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
/-- Verify the signed convolution on indices 20608 through 20734.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 76870427910736369558822914242 := by
  have hc : boundaryPieceBlock 66558 20608 127 160 357 = 76870427910736369558822914242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20735 through 20735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (20735 + i + 1) *
      refinedSplineSample (66558 - (20735 + i) + 1)) = 1901369504976408232642919667 := by
  have hc : boundaryPieceBlock 66558 20735 1 160 356 = 1901369504976408232642919667 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20735. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 78771797415712777791465833909 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20736 through 20862.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (20736 + i + 1) *
      refinedSplineSample (66558 - (20736 + i) + 1)) = 421022062476752012966115042320 := by
  have hc : boundaryPieceBlock 66558 20736 127 161 356 = 421022062476752012966115042320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20862. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 499793859892464790757580876229 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20863 through 20863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (20863 + i + 1) *
      refinedSplineSample (66558 - (20863 + i) + 1)) = 4789296810385875349552361358 := by
  have hc : boundaryPieceBlock 66558 20863 1 161 355 = 4789296810385875349552361358 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20863. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 504583156702850666107133237587 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20864 through 20990.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (20864 + i + 1) *
      refinedSplineSample (66558 - (20864 + i) + 1)) = 810858268933069893230117794164 := by
  have hc : boundaryPieceBlock 66558 20864 127 162 355 = 810858268933069893230117794164 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20990. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 1315441425635920559337251031751 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20991 through 20991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (20991 + i + 1) *
      refinedSplineSample (66558 - (20991 + i) + 1)) = 8042231388257569355843853716 := by
  have hc : boundaryPieceBlock 66558 20991 1 162 354 = 8042231388257569355843853716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20991. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 1323483657024178128693094885467 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20992 through 21118.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (20992 + i + 1) *
      refinedSplineSample (66558 - (20992 + i) + 1)) = 1247663359617007115720394316063 := by
  have hc : boundaryPieceBlock 66558 20992 127 163 354 = 1247663359617007115720394316063 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21118. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 2571147016641185244413489201530 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21119 through 21119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (21119 + i + 1) *
      refinedSplineSample (66558 - (21119 + i) + 1)) = 11669639418053851862573059725 := by
  have hc : boundaryPieceBlock 66558 21119 1 163 353 = 11669639418053851862573059725 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21119. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 2582816656059239096276062261255 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21120 through 21246.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (21120 + i + 1) *
      refinedSplineSample (66558 - (21120 + i) + 1)) = 1732586834475989103482655378960 := by
  have hc : boundaryPieceBlock 66558 21120 127 164 353 = 1732586834475989103482655378960 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21246. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 4315403490535228199758717640215 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21247 through 21247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (21247 + i + 1) *
      refinedSplineSample (66558 - (21247 + i) + 1)) = 15680171606379638034124122465 := by
  have hc : boundaryPieceBlock 66558 21247 1 164 352 = 15680171606379638034124122465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21247. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 4331083662141607837792841762680 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21248 through 21374.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (21248 + i + 1) *
      refinedSplineSample (66558 - (21248 + i) + 1)) = 2266656026455373057245132410944 := by
  have hc : boundaryPieceBlock 66558 21248 127 165 352 = 2266656026455373057245132410944 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21374. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 6597739688596980895037974173624 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21375 through 21375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (21375 + i + 1) *
      refinedSplineSample (66558 - (21375 + i) + 1)) = 20081230953759564579700248668 := by
  have hc : boundaryPieceBlock 66558 21375 1 165 351 = 20081230953759564579700248668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21375. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 6617820919550740459617674422292 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21376 through 21502.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (21376 + i + 1) *
      refinedSplineSample (66558 - (21376 + i) + 1)) = 2850667800796421072471030704884 := by
  have hc : boundaryPieceBlock 66558 21376 127 166 351 = 2850667800796421072471030704884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21502. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 9468488720347161532088705127176 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21503 through 21503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (21503 + i + 1) *
      refinedSplineSample (66558 - (21503 + i) + 1)) = 24877916275191931474589823975 := by
  have hc : boundaryPieceBlock 66558 21503 1 166 350 = 24877916275191931474589823975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21503. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 9493366636622353463563294951151 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21504 through 21630.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (21504 + i + 1) *
      refinedSplineSample (66558 - (21504 + i) + 1)) = 3485150835646049672518267100741 := by
  have hc : boundaryPieceBlock 66558 21504 127 167 350 = 3485150835646049672518267100741 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21630. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 12978517472268403136081562051892 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21631 through 21631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (21631 + i + 1) *
      refinedSplineSample (66558 - (21631 + i) + 1)) = 30073553554595551806653931941 := by
  have hc : boundaryPieceBlock 66558 21631 1 167 349 = 30073553554595551806653931941 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21631. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 13008591025822998687888215983833 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66558 - (20608 + i) + 1)) = 13008591025822998687888215983833 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
