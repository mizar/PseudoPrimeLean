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
/-- Verify the signed convolution on indices 49280 through 49404.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 64272935446858272888660484644 := by
  have hc : boundaryPieceBlock 66556 49280 125 384 133 = 64272935446858272888660484644 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49405 through 49407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (49405 + i + 1) *
      refinedSplineSample (66556 - (49405 + i) + 1)) = 2164265308693616874495399155 := by
  have hc : boundaryPieceBlock 66556 49405 3 384 132 = 2164265308693616874495399155 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49407. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 66437200755551889763155883799 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49408 through 49532.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (49408 + i + 1) *
      refinedSplineSample (66556 - (49408 + i) + 1)) = 113110716626698585003708169261 := by
  have hc : boundaryPieceBlock 66556 49408 125 385 132 = 113110716626698585003708169261 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49532. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 179547917382250474766864053060 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49533 through 49535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (49533 + i + 1) *
      refinedSplineSample (66556 - (49533 + i) + 1)) = 3228396709895059147731106877 := by
  have hc : boundaryPieceBlock 66556 49533 3 385 131 = 3228396709895059147731106877 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49535. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 182776314092145533914595159937 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49536 through 49660.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (49536 + i + 1) *
      refinedSplineSample (66556 - (49536 + i) + 1)) = 152980504789390488072533891756 := by
  have hc : boundaryPieceBlock 66556 49536 125 386 131 = 152980504789390488072533891756 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49660. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 335756818881536021987129051693 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49661 through 49663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (49661 + i + 1) *
      refinedSplineSample (66556 - (49661 + i) + 1)) = 4078324685947631723479575217 := by
  have hc : boundaryPieceBlock 66556 49661 3 386 130 = 4078324685947631723479575217 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49663. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 339835143567483653710608626910 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49664 through 49788.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (49664 + i + 1) *
      refinedSplineSample (66556 - (49664 + i) + 1)) = 183965630145302290670228700460 := by
  have hc : boundaryPieceBlock 66556 49664 125 387 130 = 183965630145302290670228700460 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49788. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 523800773712785944380837327370 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49789 through 49791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (49789 + i + 1) *
      refinedSplineSample (66556 - (49789 + i) + 1)) = 4716415020547743028352697816 := by
  have hc : boundaryPieceBlock 66556 49789 3 387 129 = 4716415020547743028352697816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49791. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 528517188733333687409190025186 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49792 through 49916.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (49792 + i + 1) *
      refinedSplineSample (66556 - (49792 + i) + 1)) = 206234759134165904035602574634 := by
  have hc : boundaryPieceBlock 66556 49792 125 388 129 = 206234759134165904035602574634 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49916. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 734751947867499591444792599820 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49917 through 49919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (49917 + i + 1) *
      refinedSplineSample (66556 - (49917 + i) + 1)) = 5148955986419320580222333178 := by
  have hc : boundaryPieceBlock 66556 49917 3 388 128 = 5148955986419320580222333178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49919. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 739900903853918912025014932998 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49920 through 50044.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (49920 + i + 1) *
      refinedSplineSample (66556 - (49920 + i) + 1)) = 220205685014326839440941752044 := by
  have hc : boundaryPieceBlock 66556 49920 125 389 128 = 220205685014326839440941752044 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50044. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 960106588868245751465956685042 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50045 through 50047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (50045 + i + 1) *
      refinedSplineSample (66556 - (50045 + i) + 1)) = 5389518375106704450903528430 := by
  have hc : boundaryPieceBlock 66556 50045 3 389 127 = 5389518375106704450903528430 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50047. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 965496107243352455916860213472 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50048 through 50172.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (50048 + i + 1) *
      refinedSplineSample (66556 - (50048 + i) + 1)) = 226494984625874127011236622377 := by
  have hc : boundaryPieceBlock 66556 50048 125 390 127 = 226494984625874127011236622377 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50172. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1191991091869226582928096835849 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50173 through 50175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (50173 + i + 1) *
      refinedSplineSample (66556 - (50173 + i) + 1)) = 5453889504922711209506941975 := by
  have hc : boundaryPieceBlock 66556 50173 3 390 126 = 5453889504922711209506941975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50175. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1197444981374149294137603777824 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50176 through 50300.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (50176 + i + 1) *
      refinedSplineSample (66556 - (50176 + i) + 1)) = 225844967531865646627601230550 := by
  have hc : boundaryPieceBlock 66556 50176 125 391 126 = 225844967531865646627601230550 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50300. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1423289948906014940765205008374 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50301 through 50303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (50301 + i + 1) *
      refinedSplineSample (66556 - (50301 + i) + 1)) = 5361926730210301167192491679 := by
  have hc : boundaryPieceBlock 66556 50301 3 391 125 = 5361926730210301167192491679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50303. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1428651875636225241932397500053 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66556 - (49280 + i) + 1)) = 1428651875636225241932397500053 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
