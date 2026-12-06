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
/-- Verify the signed convolution on indices 13440 through 13566.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = 540962995245561342769464171 := by
  have hc : boundaryPieceBlock 66558 13440 127 104 413 = 540962995245561342769464171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13567 through 13567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (13567 + i + 1) *
      refinedSplineSample (66558 - (13567 + i) + 1)) = -10215148503404493615601152 := by
  have hc : boundaryPieceBlock 66558 13567 1 104 412 = -10215148503404493615601152 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13567. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = 530747846742156849153863019 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13568 through 13694.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (13568 + i + 1) *
      refinedSplineSample (66558 - (13568 + i) + 1)) = -3125880999477543628495209989 := by
  have hc : boundaryPieceBlock 66558 13568 127 105 412 = -3125880999477543628495209989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13694. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -2595133152735386779341346970 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13695 through 13695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (13695 + i + 1) *
      refinedSplineSample (66558 - (13695 + i) + 1)) = -38753263129962909381448896 := by
  have hc : boundaryPieceBlock 66558 13695 1 105 411 = -38753263129962909381448896 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13695. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -2633886415865349688722795866 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13696 through 13822.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (13696 + i + 1) *
      refinedSplineSample (66558 - (13696 + i) + 1)) = -6599836651207074958050636520 := by
  have hc : boundaryPieceBlock 66558 13696 127 106 411 = -6599836651207074958050636520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13822. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -9233723067072424646773432386 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13823 through 13823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (13823 + i + 1) *
      refinedSplineSample (66558 - (13823 + i) + 1)) = -64453861733313235653216379 := by
  have hc : boundaryPieceBlock 66558 13823 1 106 410 = -64453861733313235653216379 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13823. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -9298176928805737882426648765 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13824 through 13950.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (13824 + i + 1) *
      refinedSplineSample (66558 - (13824 + i) + 1)) = -9526086709664665410678221166 := by
  have hc : boundaryPieceBlock 66558 13824 127 107 410 = -9526086709664665410678221166 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13950. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -18824263638470403293104869931 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13951 through 13951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (13951 + i + 1) *
      refinedSplineSample (66558 - (13951 + i) + 1)) = -84301505343643626436939086 := by
  have hc : boundaryPieceBlock 66558 13951 1 107 409 = -84301505343643626436939086 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13951. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -18908565143814046919541809017 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13952 through 14078.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (13952 + i + 1) *
      refinedSplineSample (66558 - (13952 + i) + 1)) = -11497525485387315038766691726 := by
  have hc : boundaryPieceBlock 66558 13952 127 108 409 = -11497525485387315038766691726 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14078. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -30406090629201361958308500743 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14079 through 14079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (14079 + i + 1) *
      refinedSplineSample (66558 - (14079 + i) + 1)) = -94945942166692278293292393 := by
  have hc : boundaryPieceBlock 66558 14079 1 108 408 = -94945942166692278293292393 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14079. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -30501036571368054236601793136 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14080 through 14206.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (14080 + i + 1) *
      refinedSplineSample (66558 - (14080 + i) + 1)) = -12092326715295681456318253589 := by
  have hc : boundaryPieceBlock 66558 14080 127 109 408 = -12092326715295681456318253589 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14206. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -42593363286663735692920046725 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14207 through 14207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (14207 + i + 1) *
      refinedSplineSample (66558 - (14207 + i) + 1)) = -93143930325404247033593124 := by
  have hc : boundaryPieceBlock 66558 14207 1 109 407 = -93143930325404247033593124 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14207. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -42686507216989139939953639849 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14208 through 14334.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (14208 + i + 1) *
      refinedSplineSample (66558 - (14208 + i) + 1)) = -10912599848400819799611179663 := by
  have hc : boundaryPieceBlock 66558 14208 127 110 407 = -10912599848400819799611179663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14334. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -53599107065389959739564819512 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14335 through 14335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (14335 + i + 1) *
      refinedSplineSample (66558 - (14335 + i) + 1)) = -75896544732532531690379630 := by
  have hc : boundaryPieceBlock 66558 14335 1 110 406 = -75896544732532531690379630 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14335. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -53675003610122492271255199142 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14336 through 14462.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (14336 + i + 1) *
      refinedSplineSample (66558 - (14336 + i) + 1)) = -7600510666390016399228847470 := by
  have hc : boundaryPieceBlock 66558 14336 127 111 406 = -7600510666390016399228847470 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14462. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -61275514276512508670484046612 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14463 through 14463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (14463 + i + 1) *
      refinedSplineSample (66558 - (14463 + i) + 1)) = -40599168984446170980405720 := by
  have hc : boundaryPieceBlock 66558 14463 1 111 405 = -40599168984446170980405720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14463. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -61316113445496954841464452332 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66558 - (13440 + i) + 1)) = -61316113445496954841464452332 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
