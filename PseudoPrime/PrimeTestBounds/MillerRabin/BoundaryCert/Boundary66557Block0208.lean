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
/-- Verify the signed convolution on indices 13440 through 13565.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = 550978036173597063556391079 := by
  have hc : boundaryPieceBlock 66557 13440 126 104 413 = 550978036173597063556391079 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13566 through 13567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (13566 + i + 1) *
      refinedSplineSample (66557 - (13566 + i) + 1)) = -20204277302894179356856688 := by
  have hc : boundaryPieceBlock 66557 13566 2 104 412 = -20204277302894179356856688 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13567. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = 530773758870702884199534391 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13568 through 13693.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (13568 + i + 1) *
      refinedSplineSample (66557 - (13568 + i) + 1)) = -3087493861253787328508242729 := by
  have hc : boundaryPieceBlock 66557 13568 126 105 412 = -3087493861253787328508242729 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13693. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -2556720102383084444308708338 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13694 through 13695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (13694 + i + 1) *
      refinedSplineSample (66557 - (13694 + i) + 1)) = -77294947120166295367436688 := by
  have hc : boundaryPieceBlock 66557 13694 2 105 411 = -77294947120166295367436688 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13695. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -2634015049503250739676145026 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13696 through 13821.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (13696 + i + 1) *
      refinedSplineSample (66557 - (13696 + i) + 1)) = -6535884078658655791548602838 := by
  have hc : boundaryPieceBlock 66557 13696 126 106 411 = -6535884078658655791548602838 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13821. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -9169899128161906531224747864 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13822 through 13823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (13822 + i + 1) *
      refinedSplineSample (66557 - (13822 + i) + 1)) = -128731933762919187573217557 := by
  have hc : boundaryPieceBlock 66557 13822 2 106 410 = -128731933762919187573217557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13823. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -9298631061924825718797965421 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13824 through 13949.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (13824 + i + 1) *
      refinedSplineSample (66557 - (13824 + i) + 1)) = -9442370234971439977295067796 := by
  have hc : boundaryPieceBlock 66557 13824 126 107 410 = -9442370234971439977295067796 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13949. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -18741001296896265696093033217 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13950 through 13951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (13950 + i + 1) *
      refinedSplineSample (66557 - (13950 + i) + 1)) = -168487433104897407332222890 := by
  have hc : boundaryPieceBlock 66557 13950 2 107 409 = -168487433104897407332222890 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13951. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -18909488730001163103425256107 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13952 through 14077.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (13952 + i + 1) *
      refinedSplineSample (66557 - (13952 + i) + 1)) = -11403175785336111651109329384 := by
  have hc : boundaryPieceBlock 66557 13952 126 108 409 = -11403175785336111651109329384 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14077. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -30312664515337274754534585491 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14078 through 14079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (14078 + i + 1) *
      refinedSplineSample (66557 - (14078 + i) + 1)) = -189861965493447397558840361 := by
  have hc : boundaryPieceBlock 66557 14078 2 108 408 = -189861965493447397558840361 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14079. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -30502526480830722152093425852 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14080 through 14205.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (14080 + i + 1) *
      refinedSplineSample (66557 - (14080 + i) + 1)) = -11999698998890825340381628692 := by
  have hc : boundaryPieceBlock 66557 14080 126 109 408 = -11999698998890825340381628692 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14205. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -42502225479721547492475054544 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14206 through 14207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (14206 + i + 1) *
      refinedSplineSample (66557 - (14206 + i) + 1)) = -186366954504198508002516667 := by
  have hc : boundaryPieceBlock 66557 14206 2 109 407 = -186366954504198508002516667 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14207. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -42688592434225746000477571211 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14208 through 14333.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (14208 + i + 1) *
      refinedSplineSample (66557 - (14208 + i) + 1)) = -10837031410147275116918159401 := by
  have hc : boundaryPieceBlock 66557 14208 126 110 407 = -10837031410147275116918159401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14333. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -53525623844373021117395730612 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14334 through 14335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (14334 + i + 1) *
      refinedSplineSample (66557 - (14334 + i) + 1)) = -152001786024078343031403299 := by
  have hc : boundaryPieceBlock 66557 14334 2 110 406 = -152001786024078343031403299 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14335. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -53677625630397099460427133911 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14336 through 14461.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (14336 + i + 1) *
      refinedSplineSample (66557 - (14336 + i) + 1)) = -7559929949771732647012355140 := by
  have hc : boundaryPieceBlock 66557 14336 126 111 406 = -7559929949771732647012355140 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14461. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -61237555580168832107439489051 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14462 through 14463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (14462 + i + 1) *
      refinedSplineSample (66557 - (14462 + i) + 1)) = -81553112546487946644360659 := by
  have hc : boundaryPieceBlock 66557 14462 2 111 405 = -81553112546487946644360659 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14463. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -61319108692715320054083849710 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66557 - (13440 + i) + 1)) = -61319108692715320054083849710 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
