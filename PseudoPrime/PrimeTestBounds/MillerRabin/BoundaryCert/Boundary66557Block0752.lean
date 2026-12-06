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
/-- Verify the signed convolution on indices 48256 through 48381.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -597002770587292460484950944795 := by
  have hc : boundaryPieceBlock 66557 48256 126 376 141 = -597002770587292460484950944795 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48382 through 48383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (48382 + i + 1) *
      refinedSplineSample (66557 - (48382 + i) + 1)) = -8679608960910259211609626832 := by
  have hc : boundaryPieceBlock 66557 48382 2 376 140 = -8679608960910259211609626832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48383. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -605682379548202719696560571627 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48384 through 48509.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (48384 + i + 1) *
      refinedSplineSample (66557 - (48384 + i) + 1)) = -497123980660009561365669750011 := by
  have hc : boundaryPieceBlock 66557 48384 126 377 140 = -497123980660009561365669750011 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48509. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -1102806360208212281062230321638 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48510 through 48511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (48510 + i + 1) *
      refinedSplineSample (66557 - (48510 + i) + 1)) = -7108314605814025535946764663 := by
  have hc : boundaryPieceBlock 66557 48510 2 377 139 = -7108314605814025535946764663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48511. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -1109914674814026306598177086301 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48512 through 48637.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (48512 + i + 1) *
      refinedSplineSample (66557 - (48512 + i) + 1)) = -399565111993169555026868419289 := by
  have hc : boundaryPieceBlock 66557 48512 126 378 139 = -399565111993169555026868419289 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48637. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -1509479786807195861625045505590 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48638 through 48639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (48638 + i + 1) *
      refinedSplineSample (66557 - (48638 + i) + 1)) = -5586664703392500747195306195 := by
  have hc : boundaryPieceBlock 66557 48638 2 378 138 = -5586664703392500747195306195 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48639. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -1515066451510588362372240811785 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48640 through 48765.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (48640 + i + 1) *
      refinedSplineSample (66557 - (48640 + i) + 1)) = -305876549256930153958231952521 := by
  have hc : boundaryPieceBlock 66557 48640 126 379 138 = -305876549256930153958231952521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48765. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -1820943000767518516330472764306 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48766 through 48767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (48766 + i + 1) *
      refinedSplineSample (66557 - (48766 + i) + 1)) = -4137660771533895705960263210 := by
  have hc : boundaryPieceBlock 66557 48766 2 379 137 = -4137660771533895705960263210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48767. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -1825080661539052412036433027516 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48768 through 48893.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (48768 + i + 1) *
      refinedSplineSample (66557 - (48768 + i) + 1)) = -217392841711989208321936771253 := by
  have hc : boundaryPieceBlock 66557 48768 126 380 137 = -217392841711989208321936771253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48893. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2042473503251041620358369798769 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48894 through 48895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (48894 + i + 1) *
      refinedSplineSample (66557 - (48894 + i) + 1)) = -2780727827453340276786759095 := by
  have hc : boundaryPieceBlock 66557 48894 2 380 136 = -2780727827453340276786759095 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 48895. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2045254231078494960635156557864 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48896 through 49021.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (48896 + i + 1) *
      refinedSplineSample (66557 - (48896 + i) + 1)) = -135256277823745722554246961188 := by
  have hc : boundaryPieceBlock 66557 48896 126 381 136 = -135256277823745722554246961188 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49021. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2180510508902240683189403519052 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49022 through 49023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (49022 + i + 1) *
      refinedSplineSample (66557 - (49022 + i) + 1)) = -1532715471677052728654359462 := by
  have hc : boundaryPieceBlock 66557 49022 2 381 135 = -1532715471677052728654359462 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49023. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2182043224373917735918057878514 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49024 through 49149.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (49024 + i + 1) *
      refinedSplineSample (66557 - (49024 + i) + 1)) = -60424619000529354415496253022 := by
  have hc : boundaryPieceBlock 66557 49024 126 382 135 = -60424619000529354415496253022 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49149. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2242467843374447090333554131536 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49150 through 49151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (49150 + i + 1) *
      refinedSplineSample (66557 - (49150 + i) + 1)) = -407105435267527093292849868 := by
  have hc : boundaryPieceBlock 66557 49150 2 382 134 = -407105435267527093292849868 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49151. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2242874948809714617426846981404 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49152 through 49277.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (49152 + i + 1) *
      refinedSplineSample (66557 - (49152 + i) + 1)) = 6363050460030563494689289235 := by
  have hc : boundaryPieceBlock 66557 49152 126 383 134 = 6363050460030563494689289235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49277. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2236511898349684053932157692169 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49278 through 49279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (49278 + i + 1) *
      refinedSplineSample (66557 - (49278 + i) + 1)) = 586079590138550080177797892 := by
  have hc : boundaryPieceBlock 66557 49278 2 383 133 = 586079590138550080177797892 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 48256 through 49279. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2235925818759545503851979894277 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 48256 through 49279.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_752 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (48256 + i + 1) *
      refinedSplineSample (66557 - (48256 + i) + 1)) = -2235925818759545503851979894277 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
