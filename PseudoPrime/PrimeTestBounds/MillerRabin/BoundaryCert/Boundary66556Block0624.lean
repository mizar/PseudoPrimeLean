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
/-- Verify the signed convolution on indices 40064 through 40188.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 51672013038037204550817245055401 := by
  have hc : boundaryPieceBlock 66556 40064 125 312 205 = 51672013038037204550817245055401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40189 through 40191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (40189 + i + 1) *
      refinedSplineSample (66556 - (40189 + i) + 1)) = 1223679622029197396135260128603 := by
  have hc : boundaryPieceBlock 66556 40189 3 312 204 = 1223679622029197396135260128603 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40191. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 52895692660066401946952505184004 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40192 through 40316.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (40192 + i + 1) *
      refinedSplineSample (66556 - (40192 + i) + 1)) = 50295739666617485484424888334390 := by
  have hc : boundaryPieceBlock 66556 40192 125 313 204 = 50295739666617485484424888334390 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40316. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 103191432326683887431377393518394 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40317 through 40319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (40317 + i + 1) *
      refinedSplineSample (66556 - (40317 + i) + 1)) = 1190448409191254042263678197319 := by
  have hc : boundaryPieceBlock 66556 40317 3 313 203 = 1190448409191254042263678197319 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40319. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 104381880735875141473641071715713 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40320 through 40444.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (40320 + i + 1) *
      refinedSplineSample (66556 - (40320 + i) + 1)) = 48902976612422062688524153175662 := by
  have hc : boundaryPieceBlock 66556 40320 125 314 203 = 48902976612422062688524153175662 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40444. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 153284857348297204162165224891375 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40445 through 40447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (40445 + i + 1) *
      refinedSplineSample (66556 - (40445 + i) + 1)) = 1156830261232749330687834361654 := by
  have hc : boundaryPieceBlock 66556 40445 3 314 202 = 1156830261232749330687834361654 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40447. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 154441687609529953492853059253029 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40448 through 40572.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (40448 + i + 1) *
      refinedSplineSample (66556 - (40448 + i) + 1)) = 47494522360165733333655756364103 := by
  have hc : boundaryPieceBlock 66556 40448 125 315 202 = 47494522360165733333655756364103 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40572. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 201936209969695686826508815617132 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40573 through 40575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (40573 + i + 1) *
      refinedSplineSample (66556 - (40573 + i) + 1)) = 1122846314714235064572902809051 := by
  have hc : boundaryPieceBlock 66556 40573 3 315 201 = 1122846314714235064572902809051 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40575. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 203059056284409921891081718426183 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40576 through 40700.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (40576 + i + 1) *
      refinedSplineSample (66556 - (40576 + i) + 1)) = 46071287528000285340726482600743 := by
  have hc : boundaryPieceBlock 66556 40576 125 316 201 = 46071287528000285340726482600743 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40700. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 249130343812410207231808201026926 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40701 through 40703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (40701 + i + 1) *
      refinedSplineSample (66556 - (40701 + i) + 1)) = 1088518937589368785497712868267 := by
  have hc : boundaryPieceBlock 66556 40701 3 316 200 = 1088518937589368785497712868267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40703. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 250218862749999576017305913895193 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40704 through 40828.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (40704 + i + 1) *
      refinedSplineSample (66556 - (40704 + i) + 1)) = 44634230216183757293764537663623 := by
  have hc : boundaryPieceBlock 66556 40704 125 317 200 = 44634230216183757293764537663623 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40828. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 294853092966183333311070451558816 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40829 through 40831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (40829 + i + 1) *
      refinedSplineSample (66556 - (40829 + i) + 1)) = 1053872166434393761042836139050 := by
  have hc : boundaryPieceBlock 66556 40829 3 317 199 = 1053872166434393761042836139050 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40831. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 295906965132617727072113287697866 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40832 through 40956.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (40832 + i + 1) *
      refinedSplineSample (66556 - (40832 + i) + 1)) = 43184465908061063208265668675999 := by
  have hc : boundaryPieceBlock 66556 40832 125 318 199 = 43184465908061063208265668675999 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40956. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 339091431040678790280378956373865 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40957 through 40959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (40957 + i + 1) *
      refinedSplineSample (66556 - (40957 + i) + 1)) = 1018935921131932459477016213651 := by
  have hc : boundaryPieceBlock 66556 40957 3 318 198 = 1018935921131932459477016213651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40959. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 340110366961810722739855972587516 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40960 through 41084.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (40960 + i + 1) *
      refinedSplineSample (66556 - (40960 + i) + 1)) = 41723384367457134512421947506260 := by
  have hc : boundaryPieceBlock 66556 40960 125 319 198 = 41723384367457134512421947506260 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 41084. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 381833751329267857252277920093776 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41085 through 41087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (41085 + i + 1) *
      refinedSplineSample (66556 - (41085 + i) + 1)) = 983746604138695210302241302395 := by
  have hc : boundaryPieceBlock 66556 41085 3 319 197 = 983746604138695210302241302395 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 41087. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 382817497933406552462580161396171 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66556 - (40064 + i) + 1)) = 382817497933406552462580161396171 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
