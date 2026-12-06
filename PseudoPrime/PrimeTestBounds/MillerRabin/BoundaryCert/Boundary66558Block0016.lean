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
/-- Verify the signed convolution on indices 1152 through 1278.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -60483651996800904214796201 := by
  have hc : boundaryPieceBlock 66558 1152 127 8 509 = -60483651996800904214796201 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1279 through 1279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (1279 + i + 1) *
      refinedSplineSample (66558 - (1279 + i) + 1)) = -570568441701738980696391 := by
  have hc : boundaryPieceBlock 66558 1279 1 8 508 = -570568441701738980696391 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1279. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -61054220438502643195492592 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1280 through 1406.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (1280 + i + 1) *
      refinedSplineSample (66558 - (1280 + i) + 1)) = -78972737850251193839290793 := by
  have hc : boundaryPieceBlock 66558 1280 127 9 508 = -78972737850251193839290793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1406. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -140026958288753837034783385 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1407 through 1407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (1407 + i + 1) *
      refinedSplineSample (66558 - (1407 + i) + 1)) = -652521320966210742167880 := by
  have hc : boundaryPieceBlock 66558 1407 1 9 507 = -652521320966210742167880 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1407. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -140679479609720047776951265 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1408 through 1534.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (1408 + i + 1) *
      refinedSplineSample (66558 - (1408 + i) + 1)) = -81496934708581730302362098 := by
  have hc : boundaryPieceBlock 66558 1408 127 10 507 = -81496934708581730302362098 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1534. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -222176414318301778079313363 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1535 through 1535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (1535 + i + 1) *
      refinedSplineSample (66558 - (1535 + i) + 1)) = -615307751202973765800738 := by
  have hc : boundaryPieceBlock 66558 1535 1 10 506 = -615307751202973765800738 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1535. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -222791722069504751845114101 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1536 through 1662.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (1536 + i + 1) *
      refinedSplineSample (66558 - (1536 + i) + 1)) = -72215632933603661134534226 := by
  have hc : boundaryPieceBlock 66558 1536 127 11 506 = -72215632933603661134534226 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1662. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -295007355003108412979648327 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1663 through 1663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (1663 + i + 1) *
      refinedSplineSample (66558 - (1663 + i) + 1)) = -512640294369690955959504 := by
  have hc : boundaryPieceBlock 66558 1663 1 11 505 = -512640294369690955959504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1663. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -295519995297478103935607831 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1664 through 1790.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (1664 + i + 1) *
      refinedSplineSample (66558 - (1664 + i) + 1)) = -56158461956167734451688691 := by
  have hc : boundaryPieceBlock 66558 1664 127 12 505 = -56158461956167734451688691 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1790. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -351678457253645838387296522 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1791 through 1791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (1791 + i + 1) *
      refinedSplineSample (66558 - (1791 + i) + 1)) = -364457374810103198624805 := by
  have hc : boundaryPieceBlock 66558 1791 1 12 504 = -364457374810103198624805 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1791. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -352042914628455941585921327 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1792 through 1918.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (1792 + i + 1) *
      refinedSplineSample (66558 - (1792 + i) + 1)) = -34390908983350097249886527 := by
  have hc : boundaryPieceBlock 66558 1792 127 13 504 = -34390908983350097249886527 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1918. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -386433823611806038835807854 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1919 through 1919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (1919 + i + 1) *
      refinedSplineSample (66558 - (1919 + i) + 1)) = -174858907778197030448445 := by
  have hc : boundaryPieceBlock 66558 1919 1 13 503 = -174858907778197030448445 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 1919. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -386608682519584235866256299 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 1920 through 2046.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (1920 + i + 1) *
      refinedSplineSample (66558 - (1920 + i) + 1)) = -11000057803610998325517641 := by
  have hc : boundaryPieceBlock 66558 1920 127 14 503 = -11000057803610998325517641 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2046. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -397608740323195234191773940 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2047 through 2047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (2047 + i + 1) *
      refinedSplineSample (66558 - (2047 + i) + 1)) = -732609288025102287954 := by
  have hc : boundaryPieceBlock 66558 2047 1 14 502 = -732609288025102287954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2047. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -397609472932483259294061894 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2048 through 2174.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (2048 + i + 1) *
      refinedSplineSample (66558 - (2048 + i) + 1)) = 10430121277257990636620024 := by
  have hc : boundaryPieceBlock 66558 2048 127 15 502 = 10430121277257990636620024 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2174. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -387179351655225268657441870 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2175 through 2175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (2175 + i + 1) *
      refinedSplineSample (66558 - (2175 + i) + 1)) = 161432564118356869255228 := by
  have hc : boundaryPieceBlock 66558 2175 1 15 501 = 161432564118356869255228 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 1152 through 2175. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -387017919091106911788186642 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 1152 through 2175.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_16 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (1152 + i + 1) *
      refinedSplineSample (66558 - (1152 + i) + 1)) = -387017919091106911788186642 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
