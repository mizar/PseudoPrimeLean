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

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13440 through 13564.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = 560767011004608700901750409 := by
  have hc : boundaryPieceBlock 66556 13440 125 104 413 = 560767011004608700901750409 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13565 through 13567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (13565 + i + 1) *
      refinedSplineSample (66556 - (13565 + i) + 1)) = -29967338708819656753437660 := by
  have hc : boundaryPieceBlock 66556 13565 3 104 412 = -29967338708819656753437660 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13567. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = 530799672295789044148312749 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13568 through 13692.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (13568 + i + 1) *
      refinedSplineSample (66556 - (13568 + i) + 1)) = -3049318512859711828187239131 := by
  have hc : boundaryPieceBlock 66556 13568 125 105 412 = -3049318512859711828187239131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13692. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -2518518840563922784038926382 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13693 through 13695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (13693 + i + 1) *
      refinedSplineSample (66556 - (13693 + i) + 1)) = -115624849023305698019712900 := by
  have hc : boundaryPieceBlock 66556 13693 3 105 411 = -115624849023305698019712900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13695. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -2634143689587228482058639282 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13696 through 13820.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (13696 + i + 1) *
      refinedSplineSample (66556 - (13696 + i) + 1)) = -6472107693769434644756875206 := by
  have hc : boundaryPieceBlock 66556 13696 125 106 411 = -6472107693769434644756875206 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13820. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -9106251383356663126815514488 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13821 through 13823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (13821 + i + 1) *
      refinedSplineSample (66556 - (13821 + i) + 1)) = -192833834399317450392304016 := by
  have hc : boundaryPieceBlock 66556 13821 3 106 410 = -192833834399317450392304016 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13823. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -9299085217755980577207818504 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13824 through 13948.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (13824 + i + 1) *
      refinedSplineSample (66556 - (13824 + i) + 1)) = -9358769938473399902800594131 := by
  have hc : boundaryPieceBlock 66556 13824 125 107 410 = -9358769938473399902800594131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13948. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -18657855156229380480008412635 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13949 through 13951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (13949 + i + 1) *
      refinedSplineSample (66556 - (13949 + i) + 1)) = -252557206010666123182159171 := by
  have hc : boundaryPieceBlock 66556 13949 3 107 409 = -252557206010666123182159171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 13951. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -18910412362240046603190571806 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13952 through 14076.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (13952 + i + 1) *
      refinedSplineSample (66556 - (13952 + i) + 1)) = -11308856794859948829275781499 := by
  have hc : boundaryPieceBlock 66556 13952 125 108 409 = -11308856794859948829275781499 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14076. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -30219269157099995432466353305 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14077 through 14079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (14077 + i + 1) *
      refinedSplineSample (66556 - (14077 + i) + 1)) = -284747307171211383765957606 := by
  have hc : boundaryPieceBlock 66556 14077 3 108 408 = -284747307171211383765957606 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14079. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -30504016464271206816232310911 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14080 through 14204.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (14080 + i + 1) *
      refinedSplineSample (66556 - (14080 + i) + 1)) = -11906993147674294867720878071 := by
  have hc : boundaryPieceBlock 66556 14080 125 109 408 = -11906993147674294867720878071 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14204. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -42411009611945501683953188982 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14205 through 14207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (14205 + i + 1) *
      refinedSplineSample (66556 - (14205 + i) + 1)) = -279668142522348691765744986 := by
  have hc : boundaryPieceBlock 66556 14205 3 109 407 = -279668142522348691765744986 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14207. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -42690677754467850375718933968 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14208 through 14332.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (14208 + i + 1) *
      refinedSplineSample (66556 - (14208 + i) + 1)) = -10761255371260179312447880798 := by
  have hc : boundaryPieceBlock 66556 14208 125 110 407 = -10761255371260179312447880798 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14332. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -53451933125728029688166814766 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14333 through 14335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (14333 + i + 1) *
      refinedSplineSample (66556 - (14333 + i) + 1)) = -228314653762974161203640336 := by
  have hc : boundaryPieceBlock 66556 14333 3 110 406 = -228314653762974161203640336 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14335. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -53680247779491003849370455102 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14336 through 14460.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (14336 + i + 1) *
      refinedSplineSample (66556 - (14336 + i) + 1)) = -7518995646069617042490313715 := by
  have hc : boundaryPieceBlock 66556 14336 125 111 406 = -7518995646069617042490313715 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14460. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -61199243425560620891860768817 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14461 through 14463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (14461 + i + 1) *
      refinedSplineSample (66556 - (14461 + i) + 1)) = -122860660861686967480870997 := by
  have hc : boundaryPieceBlock 66556 14461 3 111 405 = -122860660861686967480870997 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 13440 through 14463. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -61322104086422307859341639814 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 13440 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_208 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66556 - (13440 + i) + 1)) = -61322104086422307859341639814 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
