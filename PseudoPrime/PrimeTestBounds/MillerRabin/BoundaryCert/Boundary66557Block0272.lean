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
/-- Verify the signed convolution on indices 17536 through 17661.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -135256277823745722554246961188 := by
  have hc : boundaryPieceBlock 66557 17536 126 136 381 = -135256277823745722554246961188 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17662 through 17663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (17662 + i + 1) *
      refinedSplineSample (66557 - (17662 + i) + 1)) = -2780727827453340276786759095 := by
  have hc : boundaryPieceBlock 66557 17662 2 136 380 = -2780727827453340276786759095 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17663. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -138037005651199062831033720283 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17664 through 17789.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (17664 + i + 1) *
      refinedSplineSample (66557 - (17664 + i) + 1)) = -217392841711989208321936771253 := by
  have hc : boundaryPieceBlock 66557 17664 126 137 380 = -217392841711989208321936771253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17789. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -355429847363188271152970491536 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17790 through 17791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (17790 + i + 1) *
      refinedSplineSample (66557 - (17790 + i) + 1)) = -4137660771533895705960263210 := by
  have hc : boundaryPieceBlock 66557 17790 2 137 379 = -4137660771533895705960263210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17791. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -359567508134722166858930754746 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17792 through 17917.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (17792 + i + 1) *
      refinedSplineSample (66557 - (17792 + i) + 1)) = -305876549256930153958231952521 := by
  have hc : boundaryPieceBlock 66557 17792 126 138 379 = -305876549256930153958231952521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17917. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -665444057391652320817162707267 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17918 through 17919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (17918 + i + 1) *
      refinedSplineSample (66557 - (17918 + i) + 1)) = -5586664703392500747195306195 := by
  have hc : boundaryPieceBlock 66557 17918 2 138 378 = -5586664703392500747195306195 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17919. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -671030722095044821564358013462 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17920 through 18045.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (17920 + i + 1) *
      refinedSplineSample (66557 - (17920 + i) + 1)) = -399565111993169555026868419289 := by
  have hc : boundaryPieceBlock 66557 17920 126 139 378 = -399565111993169555026868419289 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18045. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -1070595834088214376591226432751 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18046 through 18047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (18046 + i + 1) *
      refinedSplineSample (66557 - (18046 + i) + 1)) = -7108314605814025535946764663 := by
  have hc : boundaryPieceBlock 66557 18046 2 139 377 = -7108314605814025535946764663 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18047. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -1077704148694028402127173197414 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18048 through 18173.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (18048 + i + 1) *
      refinedSplineSample (66557 - (18048 + i) + 1)) = -497123980660009561365669750011 := by
  have hc : boundaryPieceBlock 66557 18048 126 140 377 = -497123980660009561365669750011 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18173. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -1574828129354037963492842947425 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18174 through 18175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (18174 + i + 1) *
      refinedSplineSample (66557 - (18174 + i) + 1)) = -8679608960910259211609626832 := by
  have hc : boundaryPieceBlock 66557 18174 2 140 376 = -8679608960910259211609626832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18175. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -1583507738314948222704452574257 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18176 through 18301.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (18176 + i + 1) *
      refinedSplineSample (66557 - (18176 + i) + 1)) = -597002770587292460484950944795 := by
  have hc : boundaryPieceBlock 66557 18176 126 141 376 = -597002770587292460484950944795 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18301. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -2180510508902240683189403519052 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18302 through 18303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (18302 + i + 1) *
      refinedSplineSample (66557 - (18302 + i) + 1)) = -10274346548763185901497281770 := by
  have hc : boundaryPieceBlock 66557 18302 2 141 375 = -10274346548763185901497281770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18303. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -2190784855451003869090900800822 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18304 through 18429.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (18304 + i + 1) *
      refinedSplineSample (66557 - (18304 + i) + 1)) = -697439887763347326342040118965 := by
  have hc : boundaryPieceBlock 66557 18304 126 142 375 = -697439887763347326342040118965 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18429. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -2888224743214351195432940919787 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18430 through 18431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (18430 + i + 1) *
      refinedSplineSample (66557 - (18430 + i) + 1)) = -11862881838038840138351615296 := by
  have hc : boundaryPieceBlock 66557 18430 2 142 374 = -11862881838038840138351615296 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18431. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -2900087625052390035571292535083 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18432 through 18557.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (18432 + i + 1) *
      refinedSplineSample (66557 - (18432 + i) + 1)) = -796493431524161356728963397523 := by
  have hc : boundaryPieceBlock 66557 18432 126 143 374 = -796493431524161356728963397523 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18557. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -3696581056576551392300255932606 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18558 through 18559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (18558 + i + 1) *
      refinedSplineSample (66557 - (18558 + i) + 1)) = -13413341138859820120287143340 := by
  have hc : boundaryPieceBlock 66557 18558 2 143 373 = -13413341138859820120287143340 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18559. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -3709994397715411212420543075946 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66557 - (17536 + i) + 1)) = -3709994397715411212420543075946 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
