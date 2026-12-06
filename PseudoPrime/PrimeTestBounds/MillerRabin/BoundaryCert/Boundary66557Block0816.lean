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
/-- Verify the signed convolution on indices 52352 through 52477.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -11999698998890825340381628692 := by
  have hc : boundaryPieceBlock 66557 52352 126 408 109 = -11999698998890825340381628692 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52478 through 52479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (52478 + i + 1) *
      refinedSplineSample (66557 - (52478 + i) + 1)) = -189861965493447397558840361 := by
  have hc : boundaryPieceBlock 66557 52478 2 408 108 = -189861965493447397558840361 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52479. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -12189560964384272737940469053 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52480 through 52605.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (52480 + i + 1) *
      refinedSplineSample (66557 - (52480 + i) + 1)) = -11403175785336111651109329384 := by
  have hc : boundaryPieceBlock 66557 52480 126 409 108 = -11403175785336111651109329384 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52605. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -23592736749720384389049798437 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52606 through 52607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (52606 + i + 1) *
      refinedSplineSample (66557 - (52606 + i) + 1)) = -168487433104897407332222890 := by
  have hc : boundaryPieceBlock 66557 52606 2 409 107 = -168487433104897407332222890 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52607. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -23761224182825281796382021327 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52608 through 52733.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (52608 + i + 1) *
      refinedSplineSample (66557 - (52608 + i) + 1)) = -9442370234971439977295067796 := by
  have hc : boundaryPieceBlock 66557 52608 126 410 107 = -9442370234971439977295067796 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52733. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -33203594417796721773677089123 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52734 through 52735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (52734 + i + 1) *
      refinedSplineSample (66557 - (52734 + i) + 1)) = -128731933762919187573217557 := by
  have hc : boundaryPieceBlock 66557 52734 2 410 106 = -128731933762919187573217557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52735. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -33332326351559640961250306680 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52736 through 52861.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (52736 + i + 1) *
      refinedSplineSample (66557 - (52736 + i) + 1)) = -6535884078658655791548602838 := by
  have hc : boundaryPieceBlock 66557 52736 126 411 106 = -6535884078658655791548602838 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52861. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -39868210430218296752798909518 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52862 through 52863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (52862 + i + 1) *
      refinedSplineSample (66557 - (52862 + i) + 1)) = -77294947120166295367436688 := by
  have hc : boundaryPieceBlock 66557 52862 2 411 105 = -77294947120166295367436688 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52863. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -39945505377338463048166346206 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52864 through 52989.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (52864 + i + 1) *
      refinedSplineSample (66557 - (52864 + i) + 1)) = -3087493861253787328508242729 := by
  have hc : boundaryPieceBlock 66557 52864 126 412 105 = -3087493861253787328508242729 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52989. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -43032999238592250376674588935 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52990 through 52991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (52990 + i + 1) *
      refinedSplineSample (66557 - (52990 + i) + 1)) = -20204277302894179356856688 := by
  have hc : boundaryPieceBlock 66557 52990 2 412 104 = -20204277302894179356856688 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52991. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -43053203515895144556031445623 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52992 through 53117.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (52992 + i + 1) *
      refinedSplineSample (66557 - (52992 + i) + 1)) = 550978036173597063556391079 := by
  have hc : boundaryPieceBlock 66557 52992 126 413 104 = 550978036173597063556391079 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53117. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -42502225479721547492475054544 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53118 through 53119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (53118 + i + 1) *
      refinedSplineSample (66557 - (53118 + i) + 1)) = 37386826659574208838672116 := by
  have hc : boundaryPieceBlock 66557 53118 2 413 103 = 37386826659574208838672116 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53119. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -42464838653061973283636382428 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53120 through 53245.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (53120 + i + 1) *
      refinedSplineSample (66557 - (53120 + i) + 1)) = 4071401929889427164876582744 := by
  have hc : boundaryPieceBlock 66557 53120 126 414 103 = 4071401929889427164876582744 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53245. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -38393436723172546118759799684 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53246 through 53247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (53246 + i + 1) *
      refinedSplineSample (66557 - (53246 + i) + 1)) = 90892360399191304218512935 := by
  have hc : boundaryPieceBlock 66557 53246 2 414 102 = 90892360399191304218512935 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53247. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -38302544362773354814541286749 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53248 through 53373.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (53248 + i + 1) *
      refinedSplineSample (66557 - (53248 + i) + 1)) = 7225770696620362998441139850 := by
  have hc : boundaryPieceBlock 66557 53248 126 415 102 = 7225770696620362998441139850 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53373. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -31076773666152991816100146899 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53374 through 53375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (53374 + i + 1) *
      refinedSplineSample (66557 - (53374 + i) + 1)) = 137043795800770562482243049 := by
  have hc : boundaryPieceBlock 66557 53374 2 415 101 = 137043795800770562482243049 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53375. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -30939729870352221253617903850 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66557 - (52352 + i) + 1)) = -30939729870352221253617903850 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
