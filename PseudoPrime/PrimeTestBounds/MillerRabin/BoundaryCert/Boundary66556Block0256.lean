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
/-- Verify the signed convolution on indices 16512 through 16636.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 220205685014326839440941752044 := by
  have hc : boundaryPieceBlock 66556 16512 125 128 389 = 220205685014326839440941752044 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16637 through 16639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (16637 + i + 1) *
      refinedSplineSample (66556 - (16637 + i) + 1)) = 5148955986419320580222333178 := by
  have hc : boundaryPieceBlock 66556 16637 3 128 388 = 5148955986419320580222333178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16639. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 225354641000746160021164085222 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16640 through 16764.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (16640 + i + 1) *
      refinedSplineSample (66556 - (16640 + i) + 1)) = 206234759134165904035602574634 := by
  have hc : boundaryPieceBlock 66556 16640 125 129 388 = 206234759134165904035602574634 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16764. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 431589400134912064056766659856 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16765 through 16767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (16765 + i + 1) *
      refinedSplineSample (66556 - (16765 + i) + 1)) = 4716415020547743028352697816 := by
  have hc : boundaryPieceBlock 66556 16765 3 129 387 = 4716415020547743028352697816 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16767. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 436305815155459807085119357672 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16768 through 16892.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (16768 + i + 1) *
      refinedSplineSample (66556 - (16768 + i) + 1)) = 183965630145302290670228700460 := by
  have hc : boundaryPieceBlock 66556 16768 125 130 387 = 183965630145302290670228700460 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16892. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 620271445300762097755348058132 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16893 through 16895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (16893 + i + 1) *
      refinedSplineSample (66556 - (16893 + i) + 1)) = 4078324685947631723479575217 := by
  have hc : boundaryPieceBlock 66556 16893 3 130 386 = 4078324685947631723479575217 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16895. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 624349769986709729478827633349 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16896 through 17020.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (16896 + i + 1) *
      refinedSplineSample (66556 - (16896 + i) + 1)) = 152980504789390488072533891756 := by
  have hc : boundaryPieceBlock 66556 16896 125 131 386 = 152980504789390488072533891756 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17020. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 777330274776100217551361525105 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17021 through 17023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (17021 + i + 1) *
      refinedSplineSample (66556 - (17021 + i) + 1)) = 3228396709895059147731106877 := by
  have hc : boundaryPieceBlock 66556 17021 3 131 385 = 3228396709895059147731106877 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17023. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 780558671485995276699092631982 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17024 through 17148.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (17024 + i + 1) *
      refinedSplineSample (66556 - (17024 + i) + 1)) = 113110716626698585003708169261 := by
  have hc : boundaryPieceBlock 66556 17024 125 132 385 = 113110716626698585003708169261 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17148. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 893669388112693861702800801243 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17149 through 17151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (17149 + i + 1) *
      refinedSplineSample (66556 - (17149 + i) + 1)) = 2164265308693616874495399155 := by
  have hc : boundaryPieceBlock 66556 17149 3 132 384 = 2164265308693616874495399155 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17151. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 895833653421387478577296200398 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17152 through 17276.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (17152 + i + 1) *
      refinedSplineSample (66556 - (17152 + i) + 1)) = 64272935446858272888660484644 := by
  have hc : boundaryPieceBlock 66556 17152 125 133 384 = 64272935446858272888660484644 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17276. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 960106588868245751465956685042 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17277 through 17279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (17277 + i + 1) *
      refinedSplineSample (66556 - (17277 + i) + 1)) = 884573050141542646602651353 := by
  have hc : boundaryPieceBlock 66556 17277 3 133 383 = 884573050141542646602651353 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17279. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 960991161918387294112559336395 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17280 through 17404.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (17280 + i + 1) *
      refinedSplineSample (66556 - (17280 + i) + 1)) = 6560712548145437720598363278 := by
  have hc : boundaryPieceBlock 66556 17280 125 134 383 = 6560712548145437720598363278 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17404. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 967551874466532731833157699673 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17405 through 17407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (17405 + i + 1) *
      refinedSplineSample (66556 - (17405 + i) + 1)) = -604477274622085787013020253 := by
  have hc : boundaryPieceBlock 66556 17405 3 134 382 = -604477274622085787013020253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17407. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 966947397191910646046144679420 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17408 through 17532.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (17408 + i + 1) *
      refinedSplineSample (66556 - (17408 + i) + 1)) = -59668141217552364402002412173 := by
  have hc : boundaryPieceBlock 66556 17408 125 135 382 = -59668141217552364402002412173 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17532. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 907279255974358281644142267247 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17533 through 17535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (17533 + i + 1) *
      refinedSplineSample (66556 - (17533 + i) + 1)) = -2292225319355548235911632351 := by
  have hc : boundaryPieceBlock 66556 17533 3 135 381 = -2292225319355548235911632351 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17535. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 904987030655002733408230634896 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66556 - (16512 + i) + 1)) = 904987030655002733408230634896 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
