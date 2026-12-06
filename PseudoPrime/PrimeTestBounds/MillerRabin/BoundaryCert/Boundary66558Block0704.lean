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
/-- Verify the signed convolution on indices 45184 through 45310.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 2266656026455373057245132410944 := by
  have hc : boundaryPieceBlock 66558 45184 127 352 165 = 2266656026455373057245132410944 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45311 through 45311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (45311 + i + 1) *
      refinedSplineSample (66558 - (45311 + i) + 1)) = 15680171606379638034124122465 := by
  have hc : boundaryPieceBlock 66558 45311 1 352 164 = 15680171606379638034124122465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45311. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 2282336198061752695279256533409 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45312 through 45438.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (45312 + i + 1) *
      refinedSplineSample (66558 - (45312 + i) + 1)) = 1732586834475989103482655378960 := by
  have hc : boundaryPieceBlock 66558 45312 127 353 164 = 1732586834475989103482655378960 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45438. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 4014923032537741798761911912369 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45439 through 45439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (45439 + i + 1) *
      refinedSplineSample (66558 - (45439 + i) + 1)) = 11669639418053851862573059725 := by
  have hc : boundaryPieceBlock 66558 45439 1 353 163 = 11669639418053851862573059725 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45439. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 4026592671955795650624484972094 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45440 through 45566.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (45440 + i + 1) *
      refinedSplineSample (66558 - (45440 + i) + 1)) = 1247663359617007115720394316063 := by
  have hc : boundaryPieceBlock 66558 45440 127 354 163 = 1247663359617007115720394316063 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45566. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5274256031572802766344879288157 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45567 through 45567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (45567 + i + 1) *
      refinedSplineSample (66558 - (45567 + i) + 1)) = 8042231388257569355843853716 := by
  have hc : boundaryPieceBlock 66558 45567 1 354 162 = 8042231388257569355843853716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45567. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5282298262961060335700723141873 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45568 through 45694.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (45568 + i + 1) *
      refinedSplineSample (66558 - (45568 + i) + 1)) = 810858268933069893230117794164 := by
  have hc : boundaryPieceBlock 66558 45568 127 355 162 = 810858268933069893230117794164 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45694. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6093156531894130228930840936037 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45695 through 45695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (45695 + i + 1) *
      refinedSplineSample (66558 - (45695 + i) + 1)) = 4789296810385875349552361358 := by
  have hc : boundaryPieceBlock 66558 45695 1 355 161 = 4789296810385875349552361358 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45695. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6097945828704516104280393297395 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45696 through 45822.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (45696 + i + 1) *
      refinedSplineSample (66558 - (45696 + i) + 1)) = 421022062476752012966115042320 := by
  have hc : boundaryPieceBlock 66558 45696 127 356 161 = 421022062476752012966115042320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45822. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6518967891181268117246508339715 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45823 through 45823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (45823 + i + 1) *
      refinedSplineSample (66558 - (45823 + i) + 1)) = 1901369504976408232642919667 := by
  have hc : boundaryPieceBlock 66558 45823 1 356 160 = 1901369504976408232642919667 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45823. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6520869260686244525479151259382 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45824 through 45950.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (45824 + i + 1) *
      refinedSplineSample (66558 - (45824 + i) + 1)) = 76870427910736369558822914242 := by
  have hc : boundaryPieceBlock 66558 45824 127 357 160 = 76870427910736369558822914242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45950. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6597739688596980895037974173624 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45951 through 45951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (45951 + i + 1) *
      refinedSplineSample (66558 - (45951 + i) + 1)) = -632420188810736419778728276 := by
  have hc : boundaryPieceBlock 66558 45951 1 357 159 = -632420188810736419778728276 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 45951. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6597107268408170158618195445348 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45952 through 46078.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (45952 + i + 1) *
      refinedSplineSample (66558 - (45952 + i) + 1)) = -223111323597578054432157801673 := by
  have hc : boundaryPieceBlock 66558 45952 127 358 159 = -223111323597578054432157801673 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46078. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6373995944810592104186037643675 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46079 through 46079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (46079 + i + 1) *
      refinedSplineSample (66558 - (46079 + i) + 1)) = -2825056226646880885386133416 := by
  have hc : boundaryPieceBlock 66558 46079 1 358 158 = -2825056226646880885386133416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46079. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 6371170888583945223300651510259 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46080 through 46206.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (46080 + i + 1) *
      refinedSplineSample (66558 - (46080 + i) + 1)) = -480668862481034674084830483704 := by
  have hc : boundaryPieceBlock 66558 46080 127 359 158 = -480668862481034674084830483704 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46206. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5890502026102910549215821026555 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 46207 through 46207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (46207 + i + 1) *
      refinedSplineSample (66558 - (46207 + i) + 1)) = -4690960331345401682112312804 := by
  have hc : boundaryPieceBlock 66558 46207 1 359 157 = -4690960331345401682112312804 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 45184 through 46207. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5885811065771565147533708713751 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 45184 through 46207.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_704 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (45184 + i + 1) *
      refinedSplineSample (66558 - (45184 + i) + 1)) = 5885811065771565147533708713751 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
