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
/-- Verify the signed convolution on indices 9344 through 9470.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 698020186382276250196924912 := by
  have hc : boundaryPieceBlock 66558 9344 127 72 445 = 698020186382276250196924912 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9471 through 9471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (9471 + i + 1) *
      refinedSplineSample (66558 - (9471 + i) + 1)) = 7215172990716192034378065 := by
  have hc : boundaryPieceBlock 66558 9471 1 72 444 = 7215172990716192034378065 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9471. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 705235359372992442231302977 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9472 through 9598.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (9472 + i + 1) *
      refinedSplineSample (66558 - (9472 + i) + 1)) = 1132719450672686765749020062 := by
  have hc : boundaryPieceBlock 66558 9472 127 73 444 = 1132719450672686765749020062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9598. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 1837954810045679207980323039 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9599 through 9599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (9599 + i + 1) *
      refinedSplineSample (66558 - (9599 + i) + 1)) = 10589834382000630430934480 := by
  have hc : boundaryPieceBlock 66558 9599 1 73 443 = 10589834382000630430934480 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9599. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 1848544644427679838411257519 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9600 through 9726.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (9600 + i + 1) *
      refinedSplineSample (66558 - (9600 + i) + 1)) = 1539606229630454226127147465 := by
  have hc : boundaryPieceBlock 66558 9600 127 74 443 = 1539606229630454226127147465 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9726. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 3388150874058134064538404984 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9727 through 9727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (9727 + i + 1) *
      refinedSplineSample (66558 - (9727 + i) + 1)) = 13587040354402577245908655 := by
  have hc : boundaryPieceBlock 66558 9727 1 74 442 = 13587040354402577245908655 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9727. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 3401737914412536641784313639 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9728 through 9854.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (9728 + i + 1) *
      refinedSplineSample (66558 - (9728 + i) + 1)) = 1894521473501627535689733770 := by
  have hc : boundaryPieceBlock 66558 9728 127 75 442 = 1894521473501627535689733770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9854. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 5296259387914164177474047409 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9855 through 9855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (9855 + i + 1) *
      refinedSplineSample (66558 - (9855 + i) + 1)) = 16144028893950806628859431 := by
  have hc : boundaryPieceBlock 66558 9855 1 75 441 = 16144028893950806628859431 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9855. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 5312403416808114984102906840 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9856 through 9982.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (9856 + i + 1) *
      refinedSplineSample (66558 - (9856 + i) + 1)) = 2171683003544152763033434573 := by
  have hc : boundaryPieceBlock 66558 9856 127 76 441 = 2171683003544152763033434573 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9982. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 7484086420352267747136341413 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9983 through 9983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (9983 + i + 1) *
      refinedSplineSample (66558 - (9983 + i) + 1)) = 17897440906301073101459670 := by
  have hc : boundaryPieceBlock 66558 9983 1 76 440 = 17897440906301073101459670 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9983. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 7501983861258568820237801083 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9984 through 10110.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (9984 + i + 1) *
      refinedSplineSample (66558 - (9984 + i) + 1)) = 2328217678644628880272192606 := by
  have hc : boundaryPieceBlock 66558 9984 127 77 440 = 2328217678644628880272192606 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10110. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 9830201539903197700509993689 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10111 through 10111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (10111 + i + 1) *
      refinedSplineSample (66558 - (10111 + i) + 1)) = 18568536430967737912234388 := by
  have hc : boundaryPieceBlock 66558 10111 1 77 439 = 18568536430967737912234388 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10111. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 9848770076334165438422228077 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10112 through 10238.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (10112 + i + 1) *
      refinedSplineSample (66558 - (10112 + i) + 1)) = 2331807436095227687145191880 := by
  have hc : boundaryPieceBlock 66558 10112 127 78 439 = 2331807436095227687145191880 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10238. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 12180577512429393125567419957 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10239 through 10239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (10239 + i + 1) *
      refinedSplineSample (66558 - (10239 + i) + 1)) = 17952455616455800696328256 := by
  have hc : boundaryPieceBlock 66558 10239 1 78 438 = 17952455616455800696328256 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10239. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 12198529968045848926263748213 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10240 through 10366.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (10240 + i + 1) *
      refinedSplineSample (66558 - (10240 + i) + 1)) = 2180780330568962642419866357 := by
  have hc : boundaryPieceBlock 66558 10240 127 79 438 = 2180780330568962642419866357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10366. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 14379310298614811568683614570 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10367 through 10367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (10367 + i + 1) *
      refinedSplineSample (66558 - (10367 + i) + 1)) = 16242985031202498797991237 := by
  have hc : boundaryPieceBlock 66558 10367 1 79 437 = 16242985031202498797991237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10367. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 14395553283646014067481605807 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66558 - (9344 + i) + 1)) = 14395553283646014067481605807 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
