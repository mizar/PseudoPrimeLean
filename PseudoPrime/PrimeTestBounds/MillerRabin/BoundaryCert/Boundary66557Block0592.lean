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
/-- Verify the signed convolution on indices 38016 through 38141.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 71739837041485201579350628359022 := by
  have hc : boundaryPieceBlock 66557 38016 126 296 221 = 71739837041485201579350628359022 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38142 through 38143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (38142 + i + 1) *
      refinedSplineSample (66557 - (38142 + i) + 1)) = 1130212219205060631770964312162 := by
  have hc : boundaryPieceBlock 66557 38142 2 296 220 = 1130212219205060631770964312162 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38143. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 72870049260690262211121592671184 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38144 through 38269.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (38144 + i + 1) *
      refinedSplineSample (66557 - (38144 + i) + 1)) = 70660032846617554409130313226831 := by
  have hc : boundaryPieceBlock 66557 38144 126 297 220 = 70660032846617554409130313226831 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38269. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 143530082107307816620251905898015 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38270 through 38271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (38270 + i + 1) *
      refinedSplineSample (66557 - (38270 + i) + 1)) = 1112907941281563361955491871421 := by
  have hc : boundaryPieceBlock 66557 38270 2 297 219 = 1112907941281563361955491871421 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38271. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 144642990048589379982207397769436 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38272 through 38397.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (38272 + i + 1) *
      refinedSplineSample (66557 - (38272 + i) + 1)) = 69559582138934915640140913823871 := by
  have hc : boundaryPieceBlock 66557 38272 126 298 219 = 69559582138934915640140913823871 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38397. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 214202572187524295622348311593307 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38398 through 38399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (38398 + i + 1) *
      refinedSplineSample (66557 - (38398 + i) + 1)) = 1095277915354303999269270723115 := by
  have hc : boundaryPieceBlock 66557 38398 2 298 218 = 1095277915354303999269270723115 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38399. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 215297850102878599621617582316422 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38400 through 38525.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (38400 + i + 1) *
      refinedSplineSample (66557 - (38400 + i) + 1)) = 68438722020014114747455906245467 := by
  have hc : boundaryPieceBlock 66557 38400 126 299 218 = 68438722020014114747455906245467 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38525. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 283736572122892714369073488561889 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38526 through 38527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (38526 + i + 1) *
      refinedSplineSample (66557 - (38526 + i) + 1)) = 1077325642777819655575127392672 := by
  have hc : boundaryPieceBlock 66557 38526 2 299 217 = 1077325642777819655575127392672 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38527. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 284813897765670534024648615954561 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38528 through 38653.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (38528 + i + 1) *
      refinedSplineSample (66557 - (38528 + i) + 1)) = 67297661071135297436975069999598 := by
  have hc : boundaryPieceBlock 66557 38528 126 300 217 = 67297661071135297436975069999598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38653. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 352111558836805831461623685954159 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38654 through 38655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (38654 + i + 1) *
      refinedSplineSample (66557 - (38654 + i) + 1)) = 1059054270448033598721400342674 := by
  have hc : boundaryPieceBlock 66557 38654 2 300 216 = 1059054270448033598721400342674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38655. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 353170613107253865060345086296833 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38656 through 38781.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (38656 + i + 1) *
      refinedSplineSample (66557 - (38656 + i) + 1)) = 66136589753403316438531723481148 := by
  have hc : boundaryPieceBlock 66557 38656 126 301 216 = 66136589753403316438531723481148 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38781. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 419307202860657181498876809777981 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38782 through 38783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (38782 + i + 1) *
      refinedSplineSample (66557 - (38782 + i) + 1)) = 1040466704238925517662279161241 := by
  have hc : boundaryPieceBlock 66557 38782 2 301 215 = 1040466704238925517662279161241 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38783. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 420347669564896107016539088939222 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38784 through 38909.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (38784 + i + 1) *
      refinedSplineSample (66557 - (38784 + i) + 1)) = 64955682189576349037109000477779 := by
  have hc : boundaryPieceBlock 66557 38784 126 302 215 = 64955682189576349037109000477779 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38909. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 485303351754472456053648089417001 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38910 through 38911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (38910 + i + 1) *
      refinedSplineSample (66557 - (38910 + i) + 1)) = 1021565577755325722421091130168 := by
  have hc : boundaryPieceBlock 66557 38910 2 302 214 = 1021565577755325722421091130168 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 38911. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 486324917332227781776069180547169 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38912 through 39037.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (38912 + i + 1) *
      refinedSplineSample (66557 - (38912 + i) + 1)) = 63755100413987997791998171921950 := by
  have hc : boundaryPieceBlock 66557 38912 126 303 214 = 63755100413987997791998171921950 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 39037. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 550080017746215779568067352469119 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39038 through 39039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (39038 + i + 1) *
      refinedSplineSample (66557 - (39038 + i) + 1)) = 1002353415060436744587098416080 := by
  have hc : boundaryPieceBlock 66557 39038 2 303 213 = 1002353415060436744587098416080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 38016 through 39039. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 551082371161276216312654450885199 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 38016 through 39039.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_592 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (38016 + i + 1) *
      refinedSplineSample (66557 - (38016 + i) + 1)) = 551082371161276216312654450885199 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
