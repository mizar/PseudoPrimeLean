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
/-- Verify the signed convolution on indices 55424 through 55549.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 641019340906962674045426662 := by
  have hc : boundaryPieceBlock 66557 55424 126 432 85 = 641019340906962674045426662 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55550 through 55551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (55550 + i + 1) *
      refinedSplineSample (66557 - (55550 + i) + 1)) = 10190509146185564276414040 := by
  have hc : boundaryPieceBlock 66557 55550 2 432 84 = 10190509146185564276414040 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55551. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 651209850053148238321840702 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55552 through 55677.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (55552 + i + 1) *
      refinedSplineSample (66557 - (55552 + i) + 1)) = 703321156234953199029061329 := by
  have hc : boundaryPieceBlock 66557 55552 126 433 84 = 703321156234953199029061329 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55677. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 1354531006288101437350902031 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55678 through 55679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (55678 + i + 1) *
      refinedSplineSample (66557 - (55678 + i) + 1)) = 12553765882523421401840754 := by
  have hc : boundaryPieceBlock 66557 55678 2 433 83 = 12553765882523421401840754 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55679. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 1367084772170624858752742785 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55680 through 55805.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (55680 + i + 1) *
      refinedSplineSample (66557 - (55680 + i) + 1)) = 921104097075215917801688112 := by
  have hc : boundaryPieceBlock 66557 55680 126 434 83 = 921104097075215917801688112 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55805. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 2288188869245840776554430897 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55806 through 55807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (55806 + i + 1) *
      refinedSplineSample (66557 - (55806 + i) + 1)) = 16945313016118949994386220 := by
  have hc : boundaryPieceBlock 66557 55806 2 434 82 = 16945313016118949994386220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55807. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 2305134182261959726548817117 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55808 through 55933.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (55808 + i + 1) *
      refinedSplineSample (66557 - (55808 + i) + 1)) = 1235474134924121588856549926 := by
  have hc : boundaryPieceBlock 66557 55808 126 435 82 = 1235474134924121588856549926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55933. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 3540608317186081315405367043 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55934 through 55935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (55934 + i + 1) *
      refinedSplineSample (66557 - (55934 + i) + 1)) = 22361183874270610036664198 := by
  have hc : boundaryPieceBlock 66557 55934 2 435 81 = 22361183874270610036664198 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55935. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 3562969501060351925442031241 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55936 through 56061.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (55936 + i + 1) *
      refinedSplineSample (66557 - (55936 + i) + 1)) = 1581102647262698887191800221 := by
  have hc : boundaryPieceBlock 66557 55936 126 436 81 = 1581102647262698887191800221 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56061. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 5144072148323050812633831462 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56062 through 56063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (56062 + i + 1) *
      refinedSplineSample (66557 - (56062 + i) + 1)) = 27773968957984292585898614 := by
  have hc : boundaryPieceBlock 66557 56062 2 436 80 = 27773968957984292585898614 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56063. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 5171846117281035105219730076 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56064 through 56189.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (56064 + i + 1) *
      refinedSplineSample (66557 - (56064 + i) + 1)) = 1904092007569221634030887950 := by
  have hc : boundaryPieceBlock 66557 56064 126 437 80 = 1904092007569221634030887950 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56189. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 7075938124850256739250618026 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56190 through 56191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (56190 + i + 1) *
      refinedSplineSample (66557 - (56190 + i) + 1)) = 32504036435867323018245182 := by
  have hc : boundaryPieceBlock 66557 56190 2 437 79 = 32504036435867323018245182 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56191. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 7108442161286124062268863208 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56192 through 56317.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (56192 + i + 1) *
      refinedSplineSample (66557 - (56192 + i) + 1)) = 2164626543953327944035684676 := by
  have hc : boundaryPieceBlock 66557 56192 126 438 79 = 2164626543953327944035684676 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56317. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 9273068705239452006304547884 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56318 through 56319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (56318 + i + 1) *
      refinedSplineSample (66557 - (56318 + i) + 1)) = 35915972995642567997960777 := by
  have hc : boundaryPieceBlock 66557 56318 2 438 78 = 35915972995642567997960777 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56319. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 9308984678235094574302508661 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56320 through 56445.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (56320 + i + 1) *
      refinedSplineSample (66557 - (56320 + i) + 1)) = 2313958638708191422479679349 := by
  have hc : boundaryPieceBlock 66557 56320 126 439 78 = 2313958638708191422479679349 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56445. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 11622943316943285996782188010 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56446 through 56447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (56446 + i + 1) *
      refinedSplineSample (66557 - (56446 + i) + 1)) = 37138361014734312402803150 := by
  have hc : boundaryPieceBlock 66557 56446 2 439 77 = 37138361014734312402803150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56447. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 11660081677958020309184991160 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66557 - (55424 + i) + 1)) = 11660081677958020309184991160 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
