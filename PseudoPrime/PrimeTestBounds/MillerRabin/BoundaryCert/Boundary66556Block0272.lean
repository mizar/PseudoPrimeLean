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
/-- Verify the signed convolution on indices 17536 through 17660.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -133880121677199485466671359744 := by
  have hc : boundaryPieceBlock 66556 17536 125 136 381 = -133880121677199485466671359744 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17661 through 17663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (17661 + i + 1) *
      refinedSplineSample (66556 - (17661 + i) + 1)) = -4163654473297754100046972403 := by
  have hc : boundaryPieceBlock 66556 17661 3 136 380 = -4163654473297754100046972403 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17663. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -138043776150497239566718332147 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17664 through 17788.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (17664 + i + 1) *
      refinedSplineSample (66556 - (17664 + i) + 1)) = -215342833374447525555175388314 := by
  have hc : boundaryPieceBlock 66556 17664 125 137 380 = -215342833374447525555175388314 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17788. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -353386609524944765121893720461 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17789 through 17791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (17789 + i + 1) *
      refinedSplineSample (66556 - (17789 + i) + 1)) = -6198561903441738143980782037 := by
  have hc : boundaryPieceBlock 66556 17789 3 137 379 = -6198561903441738143980782037 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17791. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -359585171428386503265874502498 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17792 through 17916.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (17792 + i + 1) *
      refinedSplineSample (66556 - (17792 + i) + 1)) = -303106878937967065234709221401 := by
  have hc : boundaryPieceBlock 66556 17792 125 138 379 = -303106878937967065234709221401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17916. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -662692050366353568500583723899 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17917 through 17919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (17917 + i + 1) *
      refinedSplineSample (66556 - (17917 + i) + 1)) = -8371690194822943360732012749 := by
  have hc : boundaryPieceBlock 66556 17917 3 138 378 = -8371690194822943360732012749 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 17919. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -671063740561176511861315736648 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17920 through 18044.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (17920 + i + 1) *
      refinedSplineSample (66556 - (17920 + i) + 1)) = -396039613625786318848647287165 := by
  have hc : boundaryPieceBlock 66556 17920 125 139 378 = -396039613625786318848647287165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18044. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -1067103354186962830709963023813 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18045 through 18047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (18045 + i + 1) *
      refinedSplineSample (66556 - (18045 + i) + 1)) = -10653916626815930109834101900 := by
  have hc : boundaryPieceBlock 66556 18045 3 139 377 = -10653916626815930109834101900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18047. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -1077757270813778760819797125713 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18048 through 18172.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (18048 + i + 1) *
      refinedSplineSample (66556 - (18048 + i) + 1)) = -492817904328407122844704227608 := by
  have hc : boundaryPieceBlock 66556 18048 125 140 377 = -492817904328407122844704227608 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18172. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -1570575175142185883664501353321 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18173 through 18175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (18173 + i + 1) *
      refinedSplineSample (66556 - (18173 + i) + 1)) = -13010758521326298853176483538 := by
  have hc : boundaryPieceBlock 66556 18173 3 140 376 = -13010758521326298853176483538 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18175. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -1583585933663512182517677836859 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18176 through 18300.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (18176 + i + 1) *
      refinedSplineSample (66556 - (18176 + i) + 1)) = -591904372564011617838093562942 := by
  have hc : boundaryPieceBlock 66556 18176 125 141 376 = -591904372564011617838093562942 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18300. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -2175490306227523800355771399801 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18301 through 18303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (18301 + i + 1) *
      refinedSplineSample (66556 - (18301 + i) + 1)) = -15402930900405767898461163825 := by
  have hc : boundaryPieceBlock 66556 18301 3 141 375 = -15402930900405767898461163825 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18303. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -2190893237127929568254232563626 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18304 through 18428.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (18304 + i + 1) *
      refinedSplineSample (66556 - (18304 + i) + 1)) = -691552140972385169483495824634 := by
  have hc : boundaryPieceBlock 66556 18304 125 142 375 = -691552140972385169483495824634 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18428. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -2882445378100314737737728388260 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18429 through 18431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (18429 + i + 1) *
      refinedSplineSample (66556 - (18429 + i) + 1)) = -17785981340635887493781250144 := by
  have hc : boundaryPieceBlock 66556 18429 3 142 374 = -17785981340635887493781250144 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18431. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -2900231359440950625231509638404 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18432 through 18556.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (18432 + i + 1) *
      refinedSplineSample (66556 - (18432 + i) + 1)) = -789835135281340285369284103918 := by
  have hc : boundaryPieceBlock 66556 18432 125 143 374 = -789835135281340285369284103918 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18556. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -3690066494722290910600793742322 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18557 through 18559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (18557 + i + 1) *
      refinedSplineSample (66556 - (18557 + i) + 1)) = -20112108188467330615998166590 := by
  have hc : boundaryPieceBlock 66556 18557 3 143 373 = -20112108188467330615998166590 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 17536 through 18559. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -3710178602910758241216791908912 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 17536 through 18559.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_272 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (17536 + i + 1) *
      refinedSplineSample (66556 - (17536 + i) + 1)) = -3710178602910758241216791908912 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
