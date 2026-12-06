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
/-- Verify the signed convolution on indices 17536 through 17662.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -136637391748877370549550880502 := by
  have hc : boundaryPieceBlock 66558 17536 127 136 381 = -136637391748877370549550880502 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17663 through 17663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (17663 + i + 1) *
      refinedSplineSample (66558 - (17663 + i) + 1)) = -1392843864901865513402707434 := by
  have hc : boundaryPieceBlock 66558 17663 1 136 380 = -1392843864901865513402707434 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17663. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -138030235613779236062953587936 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17664 through 17790.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (17664 + i + 1) *
      refinedSplineSample (66558 - (17664 + i) + 1)) = -219448136303008817779124285671 := by
  have hc : boundaryPieceBlock 66558 17664 127 137 380 = -219448136303008817779124285671 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17790. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -357478371916788053842077873607 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17791 through 17791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (17791 + i + 1) *
      refinedSplineSample (66558 - (17791 + i) + 1)) = -2071474142667669109361604400 := by
  have hc : boundaryPieceBlock 66558 17791 1 137 379 = -2071474142667669109361604400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17791. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -359549846059455722951439478007 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17792 through 17918.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (17792 + i + 1) *
      refinedSplineSample (66558 - (17792 + i) + 1)) = -308651758103693079468645690116 := by
  have hc : boundaryPieceBlock 66558 17792 127 138 379 = -308651758103693079468645690116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17918. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -668201604163148802420085168123 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17919 through 17919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (17919 + i + 1) *
      refinedSplineSample (66558 - (17919 + i) + 1)) = -2796101765033824983435286959 := by
  have hc : boundaryPieceBlock 66558 17919 1 138 378 = -2796101765033824983435286959 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17919. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -670997705928182627403520455082 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17920 through 18046.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (17920 + i + 1) *
      refinedSplineSample (66558 - (17920 + i) + 1)) = -403096315093868171438069077726 := by
  have hc : boundaryPieceBlock 66558 17920 127 139 378 = -403096315093868171438069077726 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18046. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -1074094021022050798841589532808 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18047 through 18047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (18047 + i + 1) *
      refinedSplineSample (66558 - (18047 + i) + 1)) = -3557009278853995046722381830 := by
  have hc : boundaryPieceBlock 66558 18047 1 139 377 = -3557009278853995046722381830 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18047. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -1077651030300904793888311914638 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18048 through 18174.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (18048 + i + 1) *
      refinedSplineSample (66558 - (18048 + i) + 1)) = -501435828781631052895226711284 := by
  have hc : boundaryPieceBlock 66558 18048 127 140 377 = -501435828781631052895226711284 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18174. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -1579086859082535846783538625922 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18175 through 18175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (18175 + i + 1) *
      refinedSplineSample (66558 - (18175 + i) + 1)) = -4342689396729917655051511840 := by
  have hc : boundaryPieceBlock 66558 18175 1 140 376 = -4342689396729917655051511840 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18175. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -1583429548479265764438590137762 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18176 through 18302.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (18176 + i + 1) *
      refinedSplineSample (66558 - (18176 + i) + 1)) = -602106897063918312414356465615 := by
  have hc : boundaryPieceBlock 66558 18176 127 141 376 = -602106897063918312414356465615 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18302. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -2185536445543184076852946603377 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18303 through 18303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (18303 + i + 1) *
      refinedSplineSample (66558 - (18303 + i) + 1)) = -5140035889617503451368776572 := by
  have hc : boundaryPieceBlock 66558 18303 1 141 375 = -5140035889617503451368776572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18303. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -2190676481432801580304315379949 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18304 through 18430.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (18304 + i + 1) *
      refinedSplineSample (66558 - (18304 + i) + 1)) = -703333198668469329913897608242 := by
  have hc : boundaryPieceBlock 66558 18304 127 142 375 = -703333198668469329913897608242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18430. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -2894009680101270910218212988191 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18431 through 18431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (18431 + i + 1) *
      refinedSplineSample (66558 - (18431 + i) + 1)) = -5934220713524336558172877216 := by
  have hc : boundaryPieceBlock 66558 18431 1 142 374 = -5934220713524336558172877216 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18431. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -2899943900814795246776385865407 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18432 through 18558.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (18432 + i + 1) *
      refinedSplineSample (66558 - (18432 + i) + 1)) = -803157000601638938128990476118 := by
  have hc : boundaryPieceBlock 66558 18432 127 143 374 = -803157000601638938128990476118 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18558. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -3703100901416434184905376341525 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18559 through 18559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (18559 + i + 1) *
      refinedSplineSample (66558 - (18559 + i) + 1)) = -6709304065976525086756500060 := by
  have hc : boundaryPieceBlock 66558 18559 1 143 373 = -6709304065976525086756500060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18559. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -3709810205482410709992132841585 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66558 - (17536 + i) + 1)) = -3709810205482410709992132841585 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
