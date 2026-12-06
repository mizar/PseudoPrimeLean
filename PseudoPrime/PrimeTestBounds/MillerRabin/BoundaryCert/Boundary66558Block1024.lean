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
/-- Verify the signed convolution on indices 65664 through 65790.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 60976942126606819028676958 := by
  have hc : boundaryPieceBlock 66558 65664 127 512 5 = 60976942126606819028676958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65791 through 65791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (65791 + i + 1) *
      refinedSplineSample (66558 - (65791 + i) + 1)) = 648928632206023265593160 := by
  have hc : boundaryPieceBlock 66558 65791 1 512 4 = 648928632206023265593160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65791. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 61625870758812842294270118 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65792 through 65918.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (65792 + i + 1) *
      refinedSplineSample (66558 - (65792 + i) + 1)) = 100872026753293338181845890 := by
  have hc : boundaryPieceBlock 66558 65792 127 513 4 = 100872026753293338181845890 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65918. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 162497897512106180476116008 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65919 through 65919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (65919 + i + 1) *
      refinedSplineSample (66558 - (65919 + i) + 1)) = 914482756219758601367780 := by
  have hc : boundaryPieceBlock 66558 65919 1 513 3 = 914482756219758601367780 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 65919. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 163412380268325939077483788 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65920 through 66046.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (65920 + i + 1) *
      refinedSplineSample (66558 - (65920 + i) + 1)) = 122171455014716965972151594 := by
  have hc : boundaryPieceBlock 66558 65920 127 514 3 = 122171455014716965972151594 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66046. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 285583835283042905049635382 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66047 through 66047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (66047 + i + 1) *
      refinedSplineSample (66558 - (66047 + i) + 1)) = 962020266226172954834884 := by
  have hc : boundaryPieceBlock 66558 66047 1 514 2 = 962020266226172954834884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66047. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 286545855549269078004470266 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66048 through 66174.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (66048 + i + 1) *
      refinedSplineSample (66558 - (66048 + i) + 1)) = 105252130198945457611045870 := by
  have hc : boundaryPieceBlock 66558 66048 127 515 2 = 105252130198945457611045870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66174. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 391797985748214535615516136 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66175 through 66175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (66175 + i + 1) *
      refinedSplineSample (66558 - (66175 + i) + 1)) = 669792535230936803201954 := by
  have hc : boundaryPieceBlock 66558 66175 1 515 1 = 669792535230936803201954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66175. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 392467778283445472418718090 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66176 through 66302.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (66176 + i + 1) *
      refinedSplineSample (66558 - (66176 + i) + 1)) = 76955273755593526441969131 := by
  have hc : boundaryPieceBlock 66558 66176 127 516 1 = 76955273755593526441969131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66302. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 469423052039038998860687221 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66303 through 66303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (66303 + i + 1) *
      refinedSplineSample (66558 - (66303 + i) + 1)) = 380705784742294296181911 := by
  have hc : boundaryPieceBlock 66558 66303 1 516 0 = 380705784742294296181911 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66303. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 469803757823781293156869132 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 255 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 66304 through 66558.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 255, refinedSplineSample (66304 + i + 1) *
      refinedSplineSample (66558 - (66304 + i) + 1)) = -268518144903630051883439816 := by
  have hc : boundaryPieceBlock 66558 66304 255 517 0 = -268518144903630051883439816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 65664 through 66558. -/
private theorem through10 : (∑ i ∈ Finset.range 895, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 201285612920151241273429316 := by
  rw [show (895 : ℕ) = 640 + 255 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 65664 through 66558.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_1024 :
    (∑ i ∈ Finset.range 895, refinedSplineSample (65664 + i + 1) *
      refinedSplineSample (66558 - (65664 + i) + 1)) = 201285612920151241273429316 :=
  through10

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
