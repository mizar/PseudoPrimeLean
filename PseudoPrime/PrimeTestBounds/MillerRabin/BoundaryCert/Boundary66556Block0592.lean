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
/-- Verify the signed convolution on indices 38016 through 38140.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 71165654984168951016464802448591 := by
  have hc : boundaryPieceBlock 66556 38016 125 296 221 = 71165654984168951016464802448591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38141 through 38143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (38141 + i + 1) *
      refinedSplineSample (66556 - (38141 + i) + 1)) = 1695202382262307750023966510894 := by
  have hc : boundaryPieceBlock 66556 38141 3 296 220 = 1695202382262307750023966510894 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38143. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 72860857366431258766488768959485 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38144 through 38268.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (38144 + i + 1) *
      refinedSplineSample (66556 - (38144 + i) + 1)) = 70094421457735692429223278865510 := by
  have hc : boundaryPieceBlock 66556 38144 125 297 220 = 70094421457735692429223278865510 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38268. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 142955278824166951195712047824995 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38269 through 38271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (38269 + i + 1) *
      refinedSplineSample (66556 - (38269 + i) + 1)) = 1669245975137799314443687130451 := by
  have hc : boundaryPieceBlock 66556 38269 3 297 219 = 1669245975137799314443687130451 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38271. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 144624524799304750510155734955446 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38272 through 38396.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (38272 + i + 1) *
      refinedSplineSample (66556 - (38272 + i) + 1)) = 69002704120577746429464459762327 := by
  have hc : boundaryPieceBlock 66556 38272 125 298 219 = 69002704120577746429464459762327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38396. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 213627228919882496939620194717773 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38397 through 38399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (38397 + i + 1) *
      refinedSplineSample (66556 - (38397 + i) + 1)) = 1642800915485229863895374971668 := by
  have hc : boundaryPieceBlock 66556 38397 3 298 218 = 1642800915485229863895374971668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38399. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 215270029835367726803515569689441 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38400 through 38524.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (38400 + i + 1) *
      refinedSplineSample (66556 - (38400 + i) + 1)) = 67890738027592128432464211093004 := by
  have hc : boundaryPieceBlock 66556 38400 125 299 218 = 67890738027592128432464211093004 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38524. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 283160767862959855235979780782445 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38525 through 38527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (38525 + i + 1) *
      refinedSplineSample (66556 - (38525 + i) + 1)) = 1615872452245802403980093468486 := by
  have hc : boundaryPieceBlock 66556 38525 3 299 217 = 1615872452245802403980093468486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38527. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 284776640315205657639959874250931 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38528 through 38652.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (38528 + i + 1) *
      refinedSplineSample (66556 - (38528 + i) + 1)) = 66758729991330907921686102591544 := by
  have hc : boundaryPieceBlock 66556 38528 125 300 217 = 66758729991330907921686102591544 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38652. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 351535370306536565561645976842475 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38653 through 38655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (38653 + i + 1) *
      refinedSplineSample (66556 - (38653 + i) + 1)) = 1588465303655689601972409833793 := by
  have hc : boundaryPieceBlock 66556 38653 3 300 216 = 1588465303655689601972409833793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38655. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 353123835610192255163618386676268 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38656 through 38780.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (38656 + i + 1) *
      refinedSplineSample (66556 - (38656 + i) + 1)) = 65606868878935962252304509411650 := by
  have hc : boundaryPieceBlock 66556 38656 125 301 216 = 65606868878935962252304509411650 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38780. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 418730704489128217415922896087918 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38781 through 38783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (38781 + i + 1) *
      refinedSplineSample (66556 - (38781 + i) + 1)) = 1560583826310046043867201420071 := by
  have hc : boundaryPieceBlock 66556 38781 3 301 215 = 1560583826310046043867201420071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38783. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 420291288315438263459790097507989 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38784 through 38908.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (38784 + i + 1) *
      refinedSplineSample (66556 - (38784 + i) + 1)) = 64435327341220128360890457331958 := by
  have hc : boundaryPieceBlock 66556 38784 125 302 215 = 64435327341220128360890457331958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38908. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 484726615656658391820680554839947 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38909 through 38911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (38909 + i + 1) *
      refinedSplineSample (66556 - (38909 + i) + 1)) = 1532231969181027306512446029738 := by
  have hc : boundaryPieceBlock 66556 38909 3 302 214 = 1532231969181027306512446029738 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38911. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 486258847625839419127193000869685 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38912 through 39036.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (38912 + i + 1) *
      refinedSplineSample (66556 - (38912 + i) + 1)) = 63244266075770631403303679411083 := by
  have hc : boundaryPieceBlock 66556 38912 125 303 214 = 63244266075770631403303679411083 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 39036. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 549503113701610050530496680280768 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39037 through 39039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (39037 + i + 1) *
      refinedSplineSample (66556 - (39037 + i) + 1)) = 1503413517419729003374320378502 := by
  have hc : boundaryPieceBlock 66556 39037 3 303 213 = 1503413517419729003374320378502 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 39039. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 551006527219029779533871000659270 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66556 - (38016 + i) + 1)) = 551006527219029779533871000659270 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
