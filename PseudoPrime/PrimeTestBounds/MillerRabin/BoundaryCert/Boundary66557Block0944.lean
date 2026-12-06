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
/-- Verify the signed convolution on indices 60544 through 60669.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = -28044840720724849197327952 := by
  have hc : boundaryPieceBlock 66557 60544 126 472 45 = -28044840720724849197327952 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60670 through 60671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (60670 + i + 1) *
      refinedSplineSample (66557 - (60670 + i) + 1)) = 20566339292343114915210 := by
  have hc : boundaryPieceBlock 66557 60670 2 472 44 = 20566339292343114915210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60671. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = -28024274381432506082412742 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60672 through 60797.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (60672 + i + 1) *
      refinedSplineSample (66557 - (60672 + i) + 1)) = 31876435878871528352905104 := by
  have hc : boundaryPieceBlock 66557 60672 126 473 44 = 31876435878871528352905104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60797. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 3852161497439022270492362 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60798 through 60799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (60798 + i + 1) *
      refinedSplineSample (66557 - (60798 + i) + 1)) = 988959009038879336213243 := by
  have hc : boundaryPieceBlock 66557 60798 2 473 43 = 988959009038879336213243 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60799. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 4841120506477901606705605 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60800 through 60925.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (60800 + i + 1) *
      refinedSplineSample (66557 - (60800 + i) + 1)) = 90963970893709615288903372 := by
  have hc : boundaryPieceBlock 66557 60800 126 474 43 = 90963970893709615288903372 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60925. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 95805091400187516895608977 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60926 through 60927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (60926 + i + 1) *
      refinedSplineSample (66557 - (60926 + i) + 1)) = 1875978730232465078226045 := by
  have hc : boundaryPieceBlock 66557 60926 2 474 42 = 1875978730232465078226045 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60927. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 97681070130419981973835022 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60928 through 61053.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (60928 + i + 1) *
      refinedSplineSample (66557 - (60928 + i) + 1)) = 141504662755559909226417582 := by
  have hc : boundaryPieceBlock 66557 60928 126 475 42 = 141504662755559909226417582 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61053. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 239185732885979891200252604 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61054 through 61055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (61054 + i + 1) *
      refinedSplineSample (66557 - (61054 + i) + 1)) = 2575777044355323854816301 := by
  have hc : boundaryPieceBlock 66557 61054 2 475 41 = 2575777044355323854816301 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61055. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 241761509930335215055068905 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61056 through 61181.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (61056 + i + 1) *
      refinedSplineSample (66557 - (61056 + i) + 1)) = 176918537304831795302631461 := by
  have hc : boundaryPieceBlock 66557 61056 126 476 41 = 176918537304831795302631461 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61181. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 418680047235167010357700366 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61182 through 61183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (61182 + i + 1) *
      refinedSplineSample (66557 - (61182 + i) + 1)) = 2986328953468971881792762 := by
  have hc : boundaryPieceBlock 66557 61182 2 476 40 = 2986328953468971881792762 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61183. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 421666376188635982239493128 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61184 through 61309.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (61184 + i + 1) *
      refinedSplineSample (66557 - (61184 + i) + 1)) = 191744026331301151429803368 := by
  have hc : boundaryPieceBlock 66557 61184 126 477 40 = 191744026331301151429803368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61309. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 613410402519937133669296496 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61310 through 61311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (61310 + i + 1) *
      refinedSplineSample (66557 - (61310 + i) + 1)) = 3046784938972361745388980 := by
  have hc : boundaryPieceBlock 66557 61310 2 477 39 = 3046784938972361745388980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61311. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 616457187458909495414685476 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61312 through 61437.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (61312 + i + 1) *
      refinedSplineSample (66557 - (61312 + i) + 1)) = 186185179710364715134130069 := by
  have hc : boundaryPieceBlock 66557 61312 126 478 39 = 186185179710364715134130069 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61437. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 802642367169274210548815545 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61438 through 61439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (61438 + i + 1) *
      refinedSplineSample (66557 - (61438 + i) + 1)) = 2817989162696238118926797 := by
  have hc : boundaryPieceBlock 66557 61438 2 478 38 = 2817989162696238118926797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61439. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 805460356331970448667742342 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61440 through 61565.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (61440 + i + 1) *
      refinedSplineSample (66557 - (61440 + i) + 1)) = 163515576015488213086950067 := by
  have hc : boundaryPieceBlock 66557 61440 126 479 38 = 163515576015488213086950067 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61565. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 968975932347458661754692409 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61566 through 61567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (61566 + i + 1) *
      refinedSplineSample (66557 - (61566 + i) + 1)) = 2337177062337811255964071 := by
  have hc : boundaryPieceBlock 66557 61566 2 479 37 = 2337177062337811255964071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61567. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 971313109409796473010656480 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66557 - (60544 + i) + 1)) = 971313109409796473010656480 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
