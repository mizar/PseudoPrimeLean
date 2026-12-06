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
/-- Verify the signed convolution on indices 27776 through 27901.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 66136589753403316438531723481148 := by
  have hc : boundaryPieceBlock 66557 27776 126 216 301 = 66136589753403316438531723481148 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27902 through 27903.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (27902 + i + 1) *
      refinedSplineSample (66557 - (27902 + i) + 1)) = 1059054270448033598721400342674 := by
  have hc : boundaryPieceBlock 66557 27902 2 216 300 = 1059054270448033598721400342674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 27903. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 67195644023851350037253123823822 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27904 through 28029.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (27904 + i + 1) *
      refinedSplineSample (66557 - (27904 + i) + 1)) = 67297661071135297436975069999598 := by
  have hc : boundaryPieceBlock 66557 27904 126 217 300 = 67297661071135297436975069999598 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28029. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 134493305094986647474228193823420 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28030 through 28031.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (28030 + i + 1) *
      refinedSplineSample (66557 - (28030 + i) + 1)) = 1077325642777819655575127392672 := by
  have hc : boundaryPieceBlock 66557 28030 2 217 299 = 1077325642777819655575127392672 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28031. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 135570630737764467129803321216092 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28032 through 28157.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (28032 + i + 1) *
      refinedSplineSample (66557 - (28032 + i) + 1)) = 68438722020014114747455906245467 := by
  have hc : boundaryPieceBlock 66557 28032 126 218 299 = 68438722020014114747455906245467 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28157. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 204009352757778581877259227461559 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28158 through 28159.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (28158 + i + 1) *
      refinedSplineSample (66557 - (28158 + i) + 1)) = 1095277915354303999269270723115 := by
  have hc : boundaryPieceBlock 66557 28158 2 218 298 = 1095277915354303999269270723115 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28159. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 205104630673132885876528498184674 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28160 through 28285.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (28160 + i + 1) *
      refinedSplineSample (66557 - (28160 + i) + 1)) = 69559582138934915640140913823871 := by
  have hc : boundaryPieceBlock 66557 28160 126 219 298 = 69559582138934915640140913823871 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28285. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 274664212812067801516669412008545 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28286 through 28287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (28286 + i + 1) *
      refinedSplineSample (66557 - (28286 + i) + 1)) = 1112907941281563361955491871421 := by
  have hc : boundaryPieceBlock 66557 28286 2 219 297 = 1112907941281563361955491871421 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28287. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 275777120753349364878624903879966 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28288 through 28413.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (28288 + i + 1) *
      refinedSplineSample (66557 - (28288 + i) + 1)) = 70660032846617554409130313226831 := by
  have hc : boundaryPieceBlock 66557 28288 126 220 297 = 70660032846617554409130313226831 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28413. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 346437153599966919287755217106797 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28414 through 28415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (28414 + i + 1) *
      refinedSplineSample (66557 - (28414 + i) + 1)) = 1130212219205060631770964312162 := by
  have hc : boundaryPieceBlock 66557 28414 2 220 296 = 1130212219205060631770964312162 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28415. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 347567365819171979919526181418959 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28416 through 28541.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (28416 + i + 1) *
      refinedSplineSample (66557 - (28416 + i) + 1)) = 71739837041485201579350628359022 := by
  have hc : boundaryPieceBlock 66557 28416 126 221 296 = 71739837041485201579350628359022 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28541. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 419307202860657181498876809777981 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28542 through 28543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (28542 + i + 1) *
      refinedSplineSample (66557 - (28542 + i) + 1)) = 1147186693271164899092714448837 := by
  have hc : boundaryPieceBlock 66557 28542 2 221 295 = 1147186693271164899092714448837 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28543. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 420454389553928346397969524226818 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28544 through 28669.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (28544 + i + 1) *
      refinedSplineSample (66557 - (28544 + i) + 1)) = 72798717211052743544041173189156 := by
  have hc : boundaryPieceBlock 66557 28544 126 222 295 = 72798717211052743544041173189156 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28669. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 493253106764981089942010697415974 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28670 through 28671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (28670 + i + 1) *
      refinedSplineSample (66557 - (28670 + i) + 1)) = 1163826599329230820462772428470 := by
  have hc : boundaryPieceBlock 66557 28670 2 222 294 = 1163826599329230820462772428470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28671. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 494416933364310320762473469844444 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28672 through 28797.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (28672 + i + 1) *
      refinedSplineSample (66557 - (28672 + i) + 1)) = 73836351841463895167825233987310 := by
  have hc : boundaryPieceBlock 66557 28672 126 223 294 = 73836351841463895167825233987310 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28797. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 568253285205774215930298703831754 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28798 through 28799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (28798 + i + 1) *
      refinedSplineSample (66557 - (28798 + i) + 1)) = 1180126501988679836652406010766 := by
  have hc : boundaryPieceBlock 66557 28798 2 223 293 = 1180126501988679836652406010766 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 27776 through 28799. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 569433411707762895766951109842520 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 27776 through 28799.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_432 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (27776 + i + 1) *
      refinedSplineSample (66557 - (27776 + i) + 1)) = 569433411707762895766951109842520 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
