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
/-- Verify the signed convolution on indices 53376 through 53501.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 9835498975519099203913033752 := by
  have hc : boundaryPieceBlock 66557 53376 126 416 101 = 9835498975519099203913033752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53502 through 53503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (53502 + i + 1) *
      refinedSplineSample (66557 - (53502 + i) + 1)) = 173414195970702570007060028 := by
  have hc : boundaryPieceBlock 66557 53502 2 416 100 = 173414195970702570007060028 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53503. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 10008913171489801773920093780 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53504 through 53629.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (53504 + i + 1) *
      refinedSplineSample (66557 - (53504 + i) + 1)) = 11777184565729179831436234038 := by
  have hc : boundaryPieceBlock 66557 53504 126 417 100 = 11777184565729179831436234038 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53629. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 21786097737218981605356327818 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53630 through 53631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (53630 + i + 1) *
      refinedSplineSample (66557 - (53630 + i) + 1)) = 198573010944381058492052841 := by
  have hc : boundaryPieceBlock 66557 53630 2 417 99 = 198573010944381058492052841 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53631. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 21984670748163362663848380659 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53632 through 53757.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (53632 + i + 1) *
      refinedSplineSample (66557 - (53632 + i) + 1)) = 13009249778282531792023584012 := by
  have hc : boundaryPieceBlock 66557 53632 126 418 99 = 13009249778282531792023584012 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53757. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 34993920526445894455871964671 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53758 through 53759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (53758 + i + 1) *
      refinedSplineSample (66557 - (53758 + i) + 1)) = 212602784989150997638964374 := by
  have hc : boundaryPieceBlock 66557 53758 2 418 98 = 212602784989150997638964374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53759. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 35206523311435045453510929045 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53760 through 53885.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (53760 + i + 1) *
      refinedSplineSample (66557 - (53760 + i) + 1)) = 13562925203402726929148597936 := by
  have hc : boundaryPieceBlock 66557 53760 126 419 98 = 13562925203402726929148597936 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53885. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 48769448514837772382659526981 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53886 through 53887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (53886 + i + 1) *
      refinedSplineSample (66557 - (53886 + i) + 1)) = 216296088934234032173362585 := by
  have hc : boundaryPieceBlock 66557 53886 2 419 97 = 216296088934234032173362585 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 53887. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 48985744603772006414832889566 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53888 through 54013.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (53888 + i + 1) *
      refinedSplineSample (66557 - (53888 + i) + 1)) = 13493243203333087725823053234 := by
  have hc : boundaryPieceBlock 66557 53888 126 420 97 = 13493243203333087725823053234 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54013. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 62478987807105094140655942800 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54014 through 54015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (54014 + i + 1) *
      refinedSplineSample (66557 - (54014 + i) + 1)) = 210593658432626897277527737 := by
  have hc : boundaryPieceBlock 66557 54014 2 420 96 = 210593658432626897277527737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54015. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 62689581465537721037933470537 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54016 through 54141.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (54016 + i + 1) *
      refinedSplineSample (66557 - (54016 + i) + 1)) = 12874892402230806555133424265 := by
  have hc : boundaryPieceBlock 66557 54016 126 421 96 = 12874892402230806555133424265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54141. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 75564473867768527593066894802 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54142 through 54143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (54142 + i + 1) *
      refinedSplineSample (66557 - (54142 + i) + 1)) = 196946070578860758417500900 := by
  have hc : boundaryPieceBlock 66557 54142 2 421 95 = 196946070578860758417500900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54143. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 75761419938347388351484395702 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54144 through 54269.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (54144 + i + 1) *
      refinedSplineSample (66557 - (54144 + i) + 1)) = 11812891462105952088227287763 := by
  have hc : boundaryPieceBlock 66557 54144 126 422 95 = 11812891462105952088227287763 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54269. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 87574311400453340439711683465 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54270 through 54271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (54270 + i + 1) *
      refinedSplineSample (66557 - (54270 + i) + 1)) = 177204651698138340304556968 := by
  have hc : boundaryPieceBlock 66557 54270 2 422 94 = 177204651698138340304556968 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54271. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 87751516052151478780016240433 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54272 through 54397.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (54272 + i + 1) *
      refinedSplineSample (66557 - (54272 + i) + 1)) = 10429239431884033233461841826 := by
  have hc : boundaryPieceBlock 66557 54272 126 423 94 = 10429239431884033233461841826 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54397. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 98180755484035512013478082259 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 54398 through 54399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (54398 + i + 1) *
      refinedSplineSample (66557 - (54398 + i) + 1)) = 153358805265896812689512720 := by
  have hc : boundaryPieceBlock 66557 54398 2 423 93 = 153358805265896812689512720 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 53376 through 54399. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 98334114289301408826167594979 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 53376 through 54399.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_832 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (53376 + i + 1) *
      refinedSplineSample (66557 - (53376 + i) + 1)) = 98334114289301408826167594979 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
