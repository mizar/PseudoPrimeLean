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
/-- Verify the signed convolution on indices 26752 through 26877.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 56146603800656165244934391848469 := by
  have hc : boundaryPieceBlock 66557 26752 126 208 309 = 56146603800656165244934391848469 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26878 through 26879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (26878 + i + 1) *
      refinedSplineSample (66557 - (26878 + i) + 1)) = 901705869583446973315490368634 := by
  have hc : boundaryPieceBlock 66557 26878 2 208 308 = 901705869583446973315490368634 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 26879. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 57048309670239612218249882217103 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26880 through 27005.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (26880 + i + 1) *
      refinedSplineSample (66557 - (26880 + i) + 1)) = 57462170858009047733264910750943 := by
  have hc : boundaryPieceBlock 66557 26880 126 209 308 = 57462170858009047733264910750943 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27005. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 114510480528248659951514792968046 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27006 through 27007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (27006 + i + 1) *
      refinedSplineSample (66557 - (27006 + i) + 1)) = 922439619957289412767387152208 := by
  have hc : boundaryPieceBlock 66557 27006 2 209 307 = 922439619957289412767387152208 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27007. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 115432920148205949364282180120254 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27008 through 27133.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (27008 + i + 1) *
      refinedSplineSample (66557 - (27008 + i) + 1)) = 58758970886009810893537257776861 := by
  have hc : boundaryPieceBlock 66557 27008 126 210 307 = 58758970886009810893537257776861 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27133. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 174191891034215760257819437897115 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27134 through 27135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (27134 + i + 1) *
      refinedSplineSample (66557 - (27134 + i) + 1)) = 942873568494722621288818896128 := by
  have hc : boundaryPieceBlock 66557 27134 2 210 306 = 942873568494722621288818896128 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27135. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 175134764602710482879108256793243 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27136 through 27261.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (27136 + i + 1) *
      refinedSplineSample (66557 - (27136 + i) + 1)) = 60036799043201320590517481940834 := by
  have hc : boundaryPieceBlock 66557 27136 126 211 306 = 60036799043201320590517481940834 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27261. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 235171563645911803469625738734077 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27262 through 27263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (27262 + i + 1) *
      refinedSplineSample (66557 - (27262 + i) + 1)) = 963005219119953308769702177647 := by
  have hc : boundaryPieceBlock 66557 27262 2 211 305 = 963005219119953308769702177647 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27263. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 236134568865031756778395440911724 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27264 through 27389.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (27264 + i + 1) *
      refinedSplineSample (66557 - (27264 + i) + 1)) = 61295520843651722185024965052334 := by
  have hc : boundaryPieceBlock 66557 27264 126 212 305 = 61295520843651722185024965052334 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27389. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 297430089708683478963420405964058 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27390 through 27391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (27390 + i + 1) *
      refinedSplineSample (66557 - (27390 + i) + 1)) = 982832626931207045359263746807 := by
  have hc : boundaryPieceBlock 66557 27390 2 212 304 = 982832626931207045359263746807 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27391. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 298412922335614686008779669710865 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27392 through 27517.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (27392 + i + 1) *
      refinedSplineSample (66557 - (27392 + i) + 1)) = 62535000741353039058195352991885 := by
  have hc : boundaryPieceBlock 66557 27392 126 213 304 = 62535000741353039058195352991885 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27517. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 360947923076967725066975022702750 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27518 through 27519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (27518 + i + 1) *
      refinedSplineSample (66557 - (27518 + i) + 1)) = 1002353415060436744587098416080 := by
  have hc : boundaryPieceBlock 66557 27518 2 213 303 = 1002353415060436744587098416080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27519. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 361950276492028161811562121118830 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27520 through 27645.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (27520 + i + 1) *
      refinedSplineSample (66557 - (27520 + i) + 1)) = 63755100413987997791998171921950 := by
  have hc : boundaryPieceBlock 66557 27520 126 214 303 = 63755100413987997791998171921950 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27645. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 425705376906016159603560293040780 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27646 through 27647.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (27646 + i + 1) *
      refinedSplineSample (66557 - (27646 + i) + 1)) = 1021565577755325722421091130168 := by
  have hc : boundaryPieceBlock 66557 27646 2 214 302 = 1021565577755325722421091130168 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27647. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 426726942483771485325981384170948 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27648 through 27773.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (27648 + i + 1) *
      refinedSplineSample (66557 - (27648 + i) + 1)) = 64955682189576349037109000477779 := by
  have hc : boundaryPieceBlock 66557 27648 126 215 302 = 64955682189576349037109000477779 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27773. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 491682624673347834363090384648727 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 27774 through 27775.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (27774 + i + 1) *
      refinedSplineSample (66557 - (27774 + i) + 1)) = 1040466704238925517662279161241 := by
  have hc : boundaryPieceBlock 66557 27774 2 215 301 = 1040466704238925517662279161241 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 26752 through 27775. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 492723091377586759880752663809968 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 26752 through 27775.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_416 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (26752 + i + 1) *
      refinedSplineSample (66557 - (26752 + i) + 1)) = 492723091377586759880752663809968 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
