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
/-- Verify the signed convolution on indices 32896 through 33020.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 92426250789953429909394509881528 := by
  have hc : boundaryPieceBlock 66556 32896 125 256 261 = 92426250789953429909394509881528 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33021 through 33023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (33021 + i + 1) *
      refinedSplineSample (66556 - (33021 + i) + 1)) = 2219134004178471549623545051764 := by
  have hc : boundaryPieceBlock 66556 33021 3 256 260 = 2219134004178471549623545051764 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33023. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 94645384794131901459018054933292 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33024 through 33148.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (33024 + i + 1) *
      refinedSplineSample (66556 - (33024 + i) + 1)) = 92490938332184682827014821319131 := by
  have hc : boundaryPieceBlock 66556 33024 125 257 260 = 92490938332184682827014821319131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33148. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 187136323126316584286032876252423 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33149 through 33151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (33149 + i + 1) *
      refinedSplineSample (66556 - (33149 + i) + 1)) = 2220298687937527289949008923320 := by
  have hc : boundaryPieceBlock 66556 33149 3 257 259 = 2220298687937527289949008923320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33151. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 189356621814254111575981885175743 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33152 through 33276.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (33152 + i + 1) *
      refinedSplineSample (66556 - (33152 + i) + 1)) = 92523297464329904300733461828547 := by
  have hc : boundaryPieceBlock 66556 33152 125 258 259 = 92523297464329904300733461828547 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33276. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 281879919278584015876715347004290 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33277 through 33279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (33277 + i + 1) *
      refinedSplineSample (66556 - (33277 + i) + 1)) = 2220687119023053470489323505030 := by
  have hc : boundaryPieceBlock 66556 33277 3 258 258 = 2220687119023053470489323505030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33279. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 284100606397607069347204670509320 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33280 through 33404.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (33280 + i + 1) *
      refinedSplineSample (66556 - (33280 + i) + 1)) = 92523297464329904300733461828547 := by
  have hc : boundaryPieceBlock 66556 33280 125 259 258 = 92523297464329904300733461828547 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33404. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 376623903861936973647938132337867 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33405 through 33407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (33405 + i + 1) *
      refinedSplineSample (66556 - (33405 + i) + 1)) = 2220298687937527289949008923320 := by
  have hc : boundaryPieceBlock 66556 33405 3 259 257 = 2220298687937527289949008923320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33407. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 378844202549874500937887141261187 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33408 through 33532.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (33408 + i + 1) *
      refinedSplineSample (66556 - (33408 + i) + 1)) = 92490938332184682827014821319131 := by
  have hc : boundaryPieceBlock 66556 33408 125 260 257 = 92490938332184682827014821319131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33532. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 471335140882059183764901962580318 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33533 through 33535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (33533 + i + 1) *
      refinedSplineSample (66556 - (33533 + i) + 1)) = 2219134004178471549623545051764 := by
  have hc : boundaryPieceBlock 66556 33533 3 260 256 = 2219134004178471549623545051764 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33535. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 473554274886237655314525507632082 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33536 through 33660.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (33536 + i + 1) *
      refinedSplineSample (66556 - (33536 + i) + 1)) = 92426250789953429909394509881528 := by
  have hc : boundaryPieceBlock 66556 33536 125 261 256 = 92426250789953429909394509881528 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33660. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 565980525676191085223920017513610 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33661 through 33663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (33661 + i + 1) *
      refinedSplineSample (66556 - (33661 + i) + 1)) = 2217193904164328134122153194728 := by
  have hc : boundaryPieceBlock 66556 33661 3 261 255 = 2217193904164328134122153194728 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33663. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 568197719580355413358042170708338 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33664 through 33788.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (33664 + i + 1) *
      refinedSplineSample (66556 - (33664 + i) + 1)) = 92329287607211598172421381973267 := by
  have hc : boundaryPieceBlock 66556 33664 125 262 255 = 92329287607211598172421381973267 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33788. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 660527007187567011530463552681605 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33789 through 33791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (33789 + i + 1) *
      refinedSplineSample (66556 - (33789 + i) + 1)) = 2214480118471358886155686867870 := by
  have hc : boundaryPieceBlock 66556 33789 3 262 254 = 2214480118471358886155686867870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33791. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 662741487306038370416619239549475 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33792 through 33916.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (33792 + i + 1) *
      refinedSplineSample (66556 - (33792 + i) + 1)) = 92200136112493465906062252217319 := by
  have hc : boundaryPieceBlock 66556 33792 125 263 254 = 92200136112493465906062252217319 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33916. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 754941623418531836322681491766794 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33917 through 33919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (33917 + i + 1) *
      refinedSplineSample (66556 - (33917 + i) + 1)) = 2210994932238915769119994737472 := by
  have hc : boundaryPieceBlock 66556 33917 3 263 253 = 2210994932238915769119994737472 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33919. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 757152618350770752091801486504266 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66556 - (32896 + i) + 1)) = 757152618350770752091801486504266 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
