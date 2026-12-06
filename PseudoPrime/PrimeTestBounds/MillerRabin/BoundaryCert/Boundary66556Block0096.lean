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
/-- Verify the signed convolution on indices 6272 through 6396.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -142355950937957254660647910 := by
  have hc : boundaryPieceBlock 66556 6272 125 48 469 = -142355950937957254660647910 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6397 through 6399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (6397 + i + 1) *
      refinedSplineSample (66556 - (6397 + i) + 1)) = -3521189913908261556432975 := by
  have hc : boundaryPieceBlock 66556 6397 3 48 468 = -3521189913908261556432975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6399. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -145877140851865516217080885 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6400 through 6524.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (6400 + i + 1) *
      refinedSplineSample (66556 - (6400 + i) + 1)) = -144589882662958633289901888 := by
  have hc : boundaryPieceBlock 66556 6400 125 49 468 = -144589882662958633289901888 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6524. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -290467023514824149506982773 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6525 through 6527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (6525 + i + 1) *
      refinedSplineSample (66556 - (6525 + i) + 1)) = -3339621824845936127603425 := by
  have hc : boundaryPieceBlock 66556 6525 3 49 467 = -3339621824845936127603425 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6527. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -293806645339670085634586198 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6528 through 6652.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (6528 + i + 1) *
      refinedSplineSample (66556 - (6528 + i) + 1)) = -127420607699922727482747119 := by
  have hc : boundaryPieceBlock 66556 6528 125 50 467 = -127420607699922727482747119 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6652. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -421227253039592813117333317 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6653 through 6655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (6653 + i + 1) *
      refinedSplineSample (66556 - (6653 + i) + 1)) = -2697312234387991853538544 := by
  have hc : boundaryPieceBlock 66556 6653 3 50 466 = -2697312234387991853538544 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6655. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -423924565273980804970871861 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6656 through 6780.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (6656 + i + 1) *
      refinedSplineSample (66556 - (6656 + i) + 1)) = -90637343270776506184072504 := by
  have hc : boundaryPieceBlock 66556 6656 125 51 466 = -90637343270776506184072504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6780. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -514561908544757311154944365 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6781 through 6783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (6781 + i + 1) *
      refinedSplineSample (66556 - (6781 + i) + 1)) = -1585251542296773760488171 := by
  have hc : boundaryPieceBlock 66556 6781 3 51 465 = -1585251542296773760488171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6783. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -516147160087054084915432536 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6784 through 6908.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (6784 + i + 1) *
      refinedSplineSample (66556 - (6784 + i) + 1)) = -37284531107473894521013595 := by
  have hc : boundaryPieceBlock 66556 6784 125 52 465 = -37284531107473894521013595 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6908. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -553431691194527979436446131 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6909 through 6911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (6909 + i + 1) *
      refinedSplineSample (66556 - (6909 + i) + 1)) = -151738636236683895032100 := by
  have hc : boundaryPieceBlock 66556 6909 3 52 464 = -151738636236683895032100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6911. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -553583429830764663331478231 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6912 through 7036.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (6912 + i + 1) *
      refinedSplineSample (66556 - (6912 + i) + 1)) = 28907545482829104192988137 := by
  have hc : boundaryPieceBlock 66556 6912 125 53 464 = 28907545482829104192988137 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7036. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -524675884347935559138490094 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7037 through 7039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (7037 + i + 1) *
      refinedSplineSample (66556 - (7037 + i) + 1)) = 1582065052165638617295330 := by
  have hc : boundaryPieceBlock 66556 7037 3 53 463 = 1582065052165638617295330 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7039. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -523093819295769920521194764 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7040 through 7164.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (7040 + i + 1) *
      refinedSplineSample (66556 - (7040 + i) + 1)) = 105387641050881316144399031 := by
  have hc : boundaryPieceBlock 66556 7040 125 54 463 = 105387641050881316144399031 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7164. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -417706178244888604376795733 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7165 through 7167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (7165 + i + 1) *
      refinedSplineSample (66556 - (7165 + i) + 1)) = 3512845456737219998093299 := by
  have hc : boundaryPieceBlock 66556 7165 3 54 462 = 3512845456737219998093299 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7167. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -414193332788151384378702434 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7168 through 7292.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (7168 + i + 1) *
      refinedSplineSample (66556 - (7168 + i) + 1)) = 191720726922715117747659219 := by
  have hc : boundaryPieceBlock 66556 7168 125 55 462 = 191720726922715117747659219 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7292. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -222472605865436266631043215 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7293 through 7295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (7293 + i + 1) *
      refinedSplineSample (66556 - (7293 + i) + 1)) = 5679433361082460908626242 := by
  have hc : boundaryPieceBlock 66556 7293 3 55 461 = 5679433361082460908626242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7295. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -216793172504353805722416973 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66556 - (6272 + i) + 1)) = -216793172504353805722416973 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
