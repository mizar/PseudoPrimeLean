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
/-- Verify the signed convolution on indices 10368 through 10492.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 1890266989089032254814829019 := by
  have hc : boundaryPieceBlock 66556 10368 125 80 437 = 1890266989089032254814829019 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10493 through 10495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (10493 + i + 1) *
      refinedSplineSample (66556 - (10493 + i) + 1)) = 41693308415870911656239307 := by
  have hc : boundaryPieceBlock 66556 10493 3 80 436 = 41693308415870911656239307 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10495. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 1931960297504903166471068326 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10496 through 10620.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (10496 + i + 1) *
      refinedSplineSample (66556 - (10496 + i) + 1)) = 1569966309272939681476881055 := by
  have hc : boundaryPieceBlock 66556 10496 125 81 436 = 1569966309272939681476881055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10620. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 3501926606777842847947949381 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10621 through 10623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (10621 + i + 1) *
      refinedSplineSample (66556 - (10621 + i) + 1)) = 33575810545863930074021971 := by
  have hc : boundaryPieceBlock 66556 10621 3 81 435 = 33575810545863930074021971 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10623. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 3535502417323706778021971352 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10624 through 10748.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (10624 + i + 1) *
      refinedSplineSample (66556 - (10624 + i) + 1)) = 1227031602894395955568414798 := by
  have hc : boundaryPieceBlock 66556 10624 125 82 435 = 1227031602894395955568414798 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10748. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 4762534020218102733590386150 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10749 through 10751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (10749 + i + 1) *
      refinedSplineSample (66556 - (10749 + i) + 1)) = 25448995226414583957777382 := by
  have hc : boundaryPieceBlock 66556 10749 3 82 434 = 25448995226414583957777382 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10751. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 4787983015444517317548163532 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10752 through 10876.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (10752 + i + 1) *
      refinedSplineSample (66556 - (10752 + i) + 1)) = 914851037336549381127361808 := by
  have hc : boundaryPieceBlock 66556 10752 125 83 434 = 914851037336549381127361808 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10876. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 5702834052781066698675525340 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10877 through 10879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (10877 + i + 1) *
      refinedSplineSample (66556 - (10877 + i) + 1)) = 18852412840219896512609588 := by
  have hc : boundaryPieceBlock 66556 10877 3 83 433 = 18852412840219896512609588 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 10879. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 5721686465621286595188134928 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10880 through 11004.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (10880 + i + 1) *
      refinedSplineSample (66556 - (10880 + i) + 1)) = 698253692255934179791083769 := by
  have hc : boundaryPieceBlock 66556 10880 125 84 433 = 698253692255934179791083769 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11004. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 6419940157877220774979218697 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11005 through 11007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (11005 + i + 1) *
      refinedSplineSample (66556 - (11005 + i) + 1)) = 15292811809261015251788586 := by
  have hc : boundaryPieceBlock 66556 11005 3 84 432 = 15292811809261015251788586 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11007. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 6435232969686481790231007283 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11008 through 11132.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (11008 + i + 1) *
      refinedSplineSample (66556 - (11008 + i) + 1)) = 635700535388219319260003752 := by
  have hc : boundaryPieceBlock 66556 11008 125 85 432 = 635700535388219319260003752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11132. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 7070933505074701109491011035 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11133 through 11135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (11133 + i + 1) *
      refinedSplineSample (66556 - (11133 + i) + 1)) = 16076877162218667732581426 := by
  have hc : boundaryPieceBlock 66556 11133 3 85 431 = 16076877162218667732581426 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11135. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 7087010382236919777223592461 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11136 through 11260.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (11136 + i + 1) *
      refinedSplineSample (66556 - (11136 + i) + 1)) = 783763900962561605347219652 := by
  have hc : boundaryPieceBlock 66556 11136 125 86 431 = 783763900962561605347219652 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11260. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 7870774283199481382570812113 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11261 through 11263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (11261 + i + 1) *
      refinedSplineSample (66556 - (11261 + i) + 1)) = 22571123748041370546549362 := by
  have hc : boundaryPieceBlock 66556 11261 3 86 430 = 22571123748041370546549362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11263. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 7893345406947522753117361475 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11264 through 11388.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (11264 + i + 1) *
      refinedSplineSample (66556 - (11264 + i) + 1)) = 1183888988743239517578430855 := by
  have hc : boundaryPieceBlock 66556 11264 125 87 430 = 1183888988743239517578430855 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11388. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 9077234395690762270695792330 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 11389 through 11391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (11389 + i + 1) *
      refinedSplineSample (66556 - (11389 + i) + 1)) = 35383171330352492294177968 := by
  have hc : boundaryPieceBlock 66556 11389 3 87 429 = 35383171330352492294177968 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 10368 through 11391. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 9112617567021114762989970298 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 10368 through 11391.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_160 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (10368 + i + 1) *
      refinedSplineSample (66556 - (10368 + i) + 1)) = 9112617567021114762989970298 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
