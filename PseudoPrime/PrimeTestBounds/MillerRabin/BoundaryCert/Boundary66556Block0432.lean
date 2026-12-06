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
/-- Verify the signed convolution on indices 27776 through 27900.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 65606868878935962252304509411650 := by
  have hc : boundaryPieceBlock 66556 27776 125 216 301 = 65606868878935962252304509411650 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27901 through 27903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (27901 + i + 1) *
      refinedSplineSample (66556 - (27901 + i) + 1)) = 1588465303655689601972409833793 := by
  have hc : boundaryPieceBlock 66556 27901 3 216 300 = 1588465303655689601972409833793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 27903. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 67195334182591651854276919245443 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27904 through 28028.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (27904 + i + 1) *
      refinedSplineSample (66556 - (27904 + i) + 1)) = 66758729991330907921686102591544 := by
  have hc : boundaryPieceBlock 66556 27904 125 217 300 = 66758729991330907921686102591544 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28028. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 133954064173922559775963021836987 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28029 through 28031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (28029 + i + 1) *
      refinedSplineSample (66556 - (28029 + i) + 1)) = 1615872452245802403980093468486 := by
  have hc : boundaryPieceBlock 66556 28029 3 217 299 = 1615872452245802403980093468486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28031. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 135569936626168362179943115305473 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28032 through 28156.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (28032 + i + 1) *
      refinedSplineSample (66556 - (28032 + i) + 1)) = 67890738027592128432464211093004 := by
  have hc : boundaryPieceBlock 66556 28032 125 218 299 = 67890738027592128432464211093004 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28156. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 203460674653760490612407326398477 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28157 through 28159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (28157 + i + 1) *
      refinedSplineSample (66556 - (28157 + i) + 1)) = 1642800915485229863895374971668 := by
  have hc : boundaryPieceBlock 66556 28157 3 218 298 = 1642800915485229863895374971668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28159. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 205103475569245720476302701370145 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28160 through 28284.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (28160 + i + 1) *
      refinedSplineSample (66556 - (28160 + i) + 1)) = 69002704120577746429464459762327 := by
  have hc : boundaryPieceBlock 66556 28160 125 219 298 = 69002704120577746429464459762327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28284. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 274106179689823466905767161132472 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28285 through 28287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (28285 + i + 1) *
      refinedSplineSample (66556 - (28285 + i) + 1)) = 1669245975137799314443687130451 := by
  have hc : boundaryPieceBlock 66556 28285 3 219 297 = 1669245975137799314443687130451 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28287. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 275775425664961266220210848262923 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28288 through 28412.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (28288 + i + 1) *
      refinedSplineSample (66556 - (28288 + i) + 1)) = 70094421457735692429223278865510 := by
  have hc : boundaryPieceBlock 66556 28288 125 220 297 = 70094421457735692429223278865510 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28412. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 345869847122696958649434127128433 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28413 through 28415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (28413 + i + 1) *
      refinedSplineSample (66556 - (28413 + i) + 1)) = 1695202382262307750023966510894 := by
  have hc : boundaryPieceBlock 66556 28413 3 220 296 = 1695202382262307750023966510894 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28415. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 347565049504959266399458093639327 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28416 through 28540.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (28416 + i + 1) *
      refinedSplineSample (66556 - (28416 + i) + 1)) = 71165654984168951016464802448591 := by
  have hc : boundaryPieceBlock 66556 28416 125 221 296 = 71165654984168951016464802448591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28540. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 418730704489128217415922896087918 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28541 through 28543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (28541 + i + 1) *
      refinedSplineSample (66556 - (28541 + i) + 1)) = 1720664057337409361209033863167 := by
  have hc : boundaryPieceBlock 66556 28541 3 221 295 = 1720664057337409361209033863167 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28543. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 420451368546465626777131929951085 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28544 through 28668.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (28544 + i + 1) *
      refinedSplineSample (66556 - (28544 + i) + 1)) = 72216129586103289835770120442162 := by
  have hc : boundaryPieceBlock 66556 28544 125 222 295 = 72216129586103289835770120442162 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28668. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 492667498132568916612902050393247 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28669 through 28671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (28669 + i + 1) *
      refinedSplineSample (66556 - (28669 + i) + 1)) = 1745623858895291733362528833885 := by
  have hc : boundaryPieceBlock 66556 28669 3 222 294 = 1745623858895291733362528833885 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28671. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 494413121991464208346264579227132 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28672 through 28796.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (28672 + i + 1) *
      refinedSplineSample (66556 - (28672 + i) + 1)) = 73245526487269431911873220539669 := by
  have hc : boundaryPieceBlock 66556 28672 125 223 294 = 73245526487269431911873220539669 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28796. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 567658648478733640258137799766801 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28797 through 28799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (28797 + i + 1) *
      refinedSplineSample (66556 - (28797 + i) + 1)) = 1770073638248295695026165676237 := by
  have hc : boundaryPieceBlock 66556 28797 3 223 293 = 1770073638248295695026165676237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28799. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 569428722116981935953163965443038 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66556 - (27776 + i) + 1)) = 569428722116981935953163965443038 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
