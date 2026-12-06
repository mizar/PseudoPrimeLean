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
/-- Verify the signed convolution on indices 48256 through 48382.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -602106897063918312414356465615 := by
  have hc : boundaryPieceBlock 66558 48256 127 376 141 = -602106897063918312414356465615 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48383 through 48383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (48383 + i + 1) *
      refinedSplineSample (66558 - (48383 + i) + 1)) = -4342689396729917655051511840 := by
  have hc : boundaryPieceBlock 66558 48383 1 376 140 = -4342689396729917655051511840 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48383. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -606449586460648230069407977455 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48384 through 48510.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (48384 + i + 1) *
      refinedSplineSample (66558 - (48384 + i) + 1)) = -501435828781631052895226711284 := by
  have hc : boundaryPieceBlock 66558 48384 127 377 140 = -501435828781631052895226711284 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48510. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -1107885415242279282964634688739 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48511 through 48511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (48511 + i + 1) *
      refinedSplineSample (66558 - (48511 + i) + 1)) = -3557009278853995046722381830 := by
  have hc : boundaryPieceBlock 66558 48511 1 377 139 = -3557009278853995046722381830 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48511. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -1111442424521133278011357070569 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48512 through 48638.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (48512 + i + 1) *
      refinedSplineSample (66558 - (48512 + i) + 1)) = -403096315093868171438069077726 := by
  have hc : boundaryPieceBlock 66558 48512 127 378 139 = -403096315093868171438069077726 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48638. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -1514538739615001449449426148295 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48639 through 48639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (48639 + i + 1) *
      refinedSplineSample (66558 - (48639 + i) + 1)) = -2796101765033824983435286959 := by
  have hc : boundaryPieceBlock 66558 48639 1 378 138 = -2796101765033824983435286959 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48639. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -1517334841380035274432861435254 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48640 through 48766.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (48640 + i + 1) *
      refinedSplineSample (66558 - (48640 + i) + 1)) = -308651758103693079468645690116 := by
  have hc : boundaryPieceBlock 66558 48640 127 379 138 = -308651758103693079468645690116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48766. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -1825986599483728353901507125370 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48767 through 48767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (48767 + i + 1) *
      refinedSplineSample (66558 - (48767 + i) + 1)) = -2071474142667669109361604400 := by
  have hc : boundaryPieceBlock 66558 48767 1 379 137 = -2071474142667669109361604400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48767. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -1828058073626396023010868729770 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48768 through 48894.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (48768 + i + 1) *
      refinedSplineSample (66558 - (48768 + i) + 1)) = -219448136303008817779124285671 := by
  have hc : boundaryPieceBlock 66558 48768 127 380 137 = -219448136303008817779124285671 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48894. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2047506209929404840789993015441 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48895 through 48895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (48895 + i + 1) *
      refinedSplineSample (66558 - (48895 + i) + 1)) = -1392843864901865513402707434 := by
  have hc : boundaryPieceBlock 66558 48895 1 380 136 = -1392843864901865513402707434 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48895. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2048899053794306706303395722875 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48896 through 49022.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (48896 + i + 1) *
      refinedSplineSample (66558 - (48896 + i) + 1)) = -136637391748877370549550880502 := by
  have hc : boundaryPieceBlock 66558 48896 127 381 136 = -136637391748877370549550880502 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49022. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2185536445543184076852946603377 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49023 through 49023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (49023 + i + 1) *
      refinedSplineSample (66558 - (49023 + i) + 1)) = -768641385383264778266135615 := by
  have hc : boundaryPieceBlock 66558 49023 1 381 135 = -768641385383264778266135615 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49023. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2186305086928567341631212738992 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49024 through 49150.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (49024 + i + 1) *
      refinedSplineSample (66558 - (49024 + i) + 1)) = -61185661224601371678805629189 := by
  have hc : boundaryPieceBlock 66558 49024 127 382 135 = -61185661224601371678805629189 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49150. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2247490748153168713310018368181 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49151 through 49151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (49151 + i + 1) *
      refinedSplineSample (66558 - (49151 + i) + 1)) = -205614155922371514820422270 := by
  have hc : boundaryPieceBlock 66558 49151 1 382 134 = -205614155922371514820422270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49151. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2247696362309091084824838790451 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49152 through 49278.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (49152 + i + 1) *
      refinedSplineSample (66558 - (49152 + i) + 1)) = 6161268950221001414810413447 := by
  have hc : boundaryPieceBlock 66558 49152 127 383 134 = 6161268950221001414810413447 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49278. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2241535093358870083410028377004 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49279 through 49279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (49279 + i + 1) *
      refinedSplineSample (66558 - (49279 + i) + 1)) = 291220663812554013463617055 := by
  have hc : boundaryPieceBlock 66558 49279 1 383 133 = 291220663812554013463617055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49279. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2241243872695057529396564759949 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66558 - (48256 + i) + 1)) = -2241243872695057529396564759949 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
