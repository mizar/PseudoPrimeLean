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
/-- Verify the signed convolution on indices 55424 through 55548.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 635700535388219319260003752 := by
  have hc : boundaryPieceBlock 66556 55424 125 432 85 = 635700535388219319260003752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55549 through 55551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (55549 + i + 1) *
      refinedSplineSample (66556 - (55549 + i) + 1)) = 15292811809261015251788586 := by
  have hc : boundaryPieceBlock 66556 55549 3 432 84 = 15292811809261015251788586 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55551. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 650993347197480334511792338 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55552 through 55676.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (55552 + i + 1) *
      refinedSplineSample (66556 - (55552 + i) + 1)) = 698253692255934179791083769 := by
  have hc : boundaryPieceBlock 66556 55552 125 433 84 = 698253692255934179791083769 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55676. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 1349247039453414514302876107 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55677 through 55679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (55677 + i + 1) *
      refinedSplineSample (66556 - (55677 + i) + 1)) = 18852412840219896512609588 := by
  have hc : boundaryPieceBlock 66556 55677 3 433 83 = 18852412840219896512609588 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55679. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 1368099452293634410815485695 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55680 through 55804.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (55680 + i + 1) *
      refinedSplineSample (66556 - (55680 + i) + 1)) = 914851037336549381127361808 := by
  have hc : boundaryPieceBlock 66556 55680 125 434 83 = 914851037336549381127361808 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55804. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 2282950489630183791942847503 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55805 through 55807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (55805 + i + 1) *
      refinedSplineSample (66556 - (55805 + i) + 1)) = 25448995226414583957777382 := by
  have hc : boundaryPieceBlock 66556 55805 3 434 82 = 25448995226414583957777382 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55807. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 2308399484856598375900624885 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55808 through 55932.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (55808 + i + 1) *
      refinedSplineSample (66556 - (55808 + i) + 1)) = 1227031602894395955568414798 := by
  have hc : boundaryPieceBlock 66556 55808 125 435 82 = 1227031602894395955568414798 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55932. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 3535431087750994331469039683 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55933 through 55935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (55933 + i + 1) *
      refinedSplineSample (66556 - (55933 + i) + 1)) = 33575810545863930074021971 := by
  have hc : boundaryPieceBlock 66556 55933 3 435 81 = 33575810545863930074021971 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 55935. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 3569006898296858261543061654 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 55936 through 56060.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (55936 + i + 1) *
      refinedSplineSample (66556 - (55936 + i) + 1)) = 1569966309272939681476881055 := by
  have hc : boundaryPieceBlock 66556 55936 125 436 81 = 1569966309272939681476881055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56060. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 5138973207569797943019942709 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56061 through 56063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (56061 + i + 1) *
      refinedSplineSample (66556 - (56061 + i) + 1)) = 41693308415870911656239307 := by
  have hc : boundaryPieceBlock 66556 56061 3 436 80 = 41693308415870911656239307 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56063. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 5180666515985668854676182016 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56064 through 56188.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (56064 + i + 1) *
      refinedSplineSample (66556 - (56064 + i) + 1)) = 1890266989089032254814829019 := by
  have hc : boundaryPieceBlock 66556 56064 125 437 80 = 1890266989089032254814829019 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56188. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 7070933505074701109491011035 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56189 through 56191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (56189 + i + 1) *
      refinedSplineSample (66556 - (56189 + i) + 1)) = 48783116351776488170004278 := by
  have hc : boundaryPieceBlock 66556 56189 3 437 79 = 48783116351776488170004278 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56191. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 7119716621426477597661015313 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56192 through 56316.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (56192 + i + 1) *
      refinedSplineSample (66556 - (56192 + i) + 1)) = 2148454734079189926255918099 := by
  have hc : boundaryPieceBlock 66556 56192 125 438 79 = 2148454734079189926255918099 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56316. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 9268171355505667523916933412 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56317 through 56319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (56317 + i + 1) *
      refinedSplineSample (66556 - (56317 + i) + 1)) = 53890486801420854669534597 := by
  have hc : boundaryPieceBlock 66556 56317 3 438 78 = 53890486801420854669534597 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56319. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 9322061842307088378586468009 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56320 through 56444.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (56320 + i + 1) *
      refinedSplineSample (66556 - (56320 + i) + 1)) = 2296098850505640466670394367 := by
  have hc : boundaryPieceBlock 66556 56320 125 439 78 = 2296098850505640466670394367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56444. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 11618160692812728845256862376 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 56445 through 56447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (56445 + i + 1) *
      refinedSplineSample (66556 - (56445 + i) + 1)) = 55709395394696414287366368 := by
  have hc : boundaryPieceBlock 66556 56445 3 439 77 = 55709395394696414287366368 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 55424 through 56447. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 11673870088207425259544228744 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 55424 through 56447.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_864 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (55424 + i + 1) *
      refinedSplineSample (66556 - (55424 + i) + 1)) = 11673870088207425259544228744 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
