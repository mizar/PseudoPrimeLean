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
/-- Verify the signed convolution on indices 55424 through 55550.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 646346440300528611592736962 := by
  have hc : boundaryPieceBlock 66558 55424 127 432 85 = 646346440300528611592736962 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55551 through 55551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (55551 + i + 1) *
      refinedSplineSample (66558 - (55551 + i) + 1)) = 5092934860955714115296400 := by
  have hc : boundaryPieceBlock 66558 55551 1 432 84 = 5092934860955714115296400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55551. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 651439375161484325708033362 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55552 through 55678.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (55552 + i + 1) *
      refinedSplineSample (66558 - (55552 + i) + 1)) = 708383893539464751351010080 := by
  have hc : boundaryPieceBlock 66558 55552 127 433 84 = 708383893539464751351010080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55678. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 1359823268700949077059043442 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55679 through 55679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (55679 + i + 1) *
      refinedSplineSample (66558 - (55679 + i) + 1)) = 6269649528291454766642040 := by
  have hc : boundaryPieceBlock 66558 55679 1 433 83 = 6269649528291454766642040 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55679. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 1366092918229240531825685482 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55680 through 55806.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (55680 + i + 1) *
      refinedSplineSample (66558 - (55680 + i) + 1)) = 927342628441563104829014236 := by
  have hc : boundaryPieceBlock 66558 55680 127 434 83 = 927342628441563104829014236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55806. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 2293435546670803636654699718 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55807 through 55807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (55807 + i + 1) *
      refinedSplineSample (66558 - (55807 + i) + 1)) = 8462325956227982211227976 := by
  have hc : boundaryPieceBlock 66558 55807 1 434 82 = 8462325956227982211227976 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55807. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 2301897872627031618865927694 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55808 through 55934.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (55808 + i + 1) *
      refinedSplineSample (66558 - (55808 + i) + 1)) = 1243895974797785951620784374 := by
  have hc : boundaryPieceBlock 66558 55808 127 435 82 = 1243895974797785951620784374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55934. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 3545793847424817570486712068 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55935 through 55935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (55935 + i + 1) *
      refinedSplineSample (66558 - (55935 + i) + 1)) = 11169248042461081559803080 := by
  have hc : boundaryPieceBlock 66558 55935 1 435 81 = 11169248042461081559803080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55935. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 3556963095467278652046515148 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55936 through 56062.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (55936 + i + 1) *
      refinedSplineSample (66558 - (55936 + i) + 1)) = 1592216298246766684863893343 := by
  have hc : boundaryPieceBlock 66558 55936 127 436 81 = 1592216298246766684863893343 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56062. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 5149179393714045336910408491 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56063 through 56063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (56063 + i + 1) *
      refinedSplineSample (66558 - (56063 + i) + 1)) = 13876193519586138614221356 := by
  have hc : boundaryPieceBlock 66558 56063 1 436 80 = 13876193519586138614221356 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56063. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 5163055587233631475524629847 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56064 through 56190.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (56064 + i + 1) *
      refinedSplineSample (66558 - (56064 + i) + 1)) = 1917895466649540071103669532 := by
  have hc : boundaryPieceBlock 66558 56064 127 437 80 = 1917895466649540071103669532 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56190. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 7080951053883171546628299379 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56191 through 56191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (56191 + i + 1) *
      refinedSplineSample (66558 - (56191 + i) + 1)) = 16242985031202498797991237 := by
  have hc : boundaryPieceBlock 66558 56191 1 437 79 = 16242985031202498797991237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56191. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 7097194038914374045426290616 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56192 through 56318.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (56192 + i + 1) *
      refinedSplineSample (66558 - (56192 + i) + 1)) = 2180780330568962642419866357 := by
  have hc : boundaryPieceBlock 66558 56192 127 438 79 = 2180780330568962642419866357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56318. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 9277974369483336687846156973 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56319 through 56319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (56319 + i + 1) *
      refinedSplineSample (66558 - (56319 + i) + 1)) = 17952455616455800696328256 := by
  have hc : boundaryPieceBlock 66558 56319 1 438 78 = 17952455616455800696328256 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56319. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 9295926825099792488542485229 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56320 through 56446.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (56320 + i + 1) *
      refinedSplineSample (66558 - (56320 + i) + 1)) = 2331807436095227687145191880 := by
  have hc : boundaryPieceBlock 66558 56320 127 439 78 = 2331807436095227687145191880 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56446. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 11627734261195020175687677109 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56447 through 56447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (56447 + i + 1) *
      refinedSplineSample (66558 - (56447 + i) + 1)) = 18568536430967737912234388 := by
  have hc : boundaryPieceBlock 66558 56447 1 439 77 = 18568536430967737912234388 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56447. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 11646302797625987913599911497 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66558 - (55424 + i) + 1)) = 11646302797625987913599911497 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
