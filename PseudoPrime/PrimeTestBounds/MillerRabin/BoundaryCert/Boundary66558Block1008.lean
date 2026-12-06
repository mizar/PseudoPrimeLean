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
/-- Verify the signed convolution on indices 64640 through 64766.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -34390908983350097249886527 := by
  have hc : boundaryPieceBlock 66558 64640 127 504 13 = -34390908983350097249886527 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64767 through 64767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (64767 + i + 1) *
      refinedSplineSample (66558 - (64767 + i) + 1)) = -364457374810103198624805 := by
  have hc : boundaryPieceBlock 66558 64767 1 504 12 = -364457374810103198624805 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64767. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -34755366358160200448511332 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64768 through 64894.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (64768 + i + 1) *
      refinedSplineSample (66558 - (64768 + i) + 1)) = -56158461956167734451688691 := by
  have hc : boundaryPieceBlock 66558 64768 127 505 12 = -56158461956167734451688691 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64894. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -90913828314327934900200023 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64895 through 64895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (64895 + i + 1) *
      refinedSplineSample (66558 - (64895 + i) + 1)) = -512640294369690955959504 := by
  have hc : boundaryPieceBlock 66558 64895 1 505 11 = -512640294369690955959504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64895. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -91426468608697625856159527 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64896 through 65022.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (64896 + i + 1) *
      refinedSplineSample (66558 - (64896 + i) + 1)) = -72215632933603661134534226 := by
  have hc : boundaryPieceBlock 66558 64896 127 506 11 = -72215632933603661134534226 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65022. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -163642101542301286990693753 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65023 through 65023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (65023 + i + 1) *
      refinedSplineSample (66558 - (65023 + i) + 1)) = -615307751202973765800738 := by
  have hc : boundaryPieceBlock 66558 65023 1 506 10 = -615307751202973765800738 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65023. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -164257409293504260756494491 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65024 through 65150.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (65024 + i + 1) *
      refinedSplineSample (66558 - (65024 + i) + 1)) = -81496934708581730302362098 := by
  have hc : boundaryPieceBlock 66558 65024 127 507 10 = -81496934708581730302362098 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65150. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -245754344002085991058856589 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65151 through 65151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (65151 + i + 1) *
      refinedSplineSample (66558 - (65151 + i) + 1)) = -652521320966210742167880 := by
  have hc : boundaryPieceBlock 66558 65151 1 507 9 = -652521320966210742167880 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65151. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -246406865323052201801024469 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65152 through 65278.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (65152 + i + 1) *
      refinedSplineSample (66558 - (65152 + i) + 1)) = -78972737850251193839290793 := by
  have hc : boundaryPieceBlock 66558 65152 127 508 9 = -78972737850251193839290793 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65278. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -325379603173303395640315262 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65279 through 65279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (65279 + i + 1) *
      refinedSplineSample (66558 - (65279 + i) + 1)) = -570568441701738980696391 := by
  have hc : boundaryPieceBlock 66558 65279 1 508 8 = -570568441701738980696391 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65279. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -325950171615005134621011653 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65280 through 65406.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (65280 + i + 1) *
      refinedSplineSample (66558 - (65280 + i) + 1)) = -60483651996800904214796201 := by
  have hc : boundaryPieceBlock 66558 65280 127 509 8 = -60483651996800904214796201 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65406. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -386433823611806038835807854 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65407 through 65407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (65407 + i + 1) *
      refinedSplineSample (66558 - (65407 + i) + 1)) = -363113521197369832652493 := by
  have hc : boundaryPieceBlock 66558 65407 1 509 7 = -363113521197369832652493 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65407. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -386796937133003408668460347 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65408 through 65534.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (65408 + i + 1) *
      refinedSplineSample (66558 - (65408 + i) + 1)) = -27491588711179992462136068 := by
  have hc : boundaryPieceBlock 66558 65408 127 510 7 = -27491588711179992462136068 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65534. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -414288525844183401130596415 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65535 through 65535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (65535 + i + 1) *
      refinedSplineSample (66558 - (65535 + i) + 1)) = -56995459134045700028462 := by
  have hc : boundaryPieceBlock 66558 65535 1 510 6 = -56995459134045700028462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65535. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -414345521303317446830624877 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65536 through 65662.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (65536 + i + 1) *
      refinedSplineSample (66558 - (65536 + i) + 1)) = 15439495979047068558777420 := by
  have hc : boundaryPieceBlock 66558 65536 127 511 6 = 15439495979047068558777420 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65662. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -398906025324270378271847457 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65663 through 65663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (65663 + i + 1) *
      refinedSplineSample (66558 - (65663 + i) + 1)) = 303386042425346690236560 := by
  have hc : boundaryPieceBlock 66558 65663 1 511 5 = 303386042425346690236560 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65663. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -398602639281845031581610897 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66558 - (64640 + i) + 1)) = -398602639281845031581610897 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
