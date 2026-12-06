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
/-- Verify the signed convolution on indices 9344 through 9469.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 690865930174100899072238378 := by
  have hc : boundaryPieceBlock 66557 9344 126 72 445 = 690865930174100899072238378 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9470 through 9471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (9470 + i + 1) *
      refinedSplineSample (66557 - (9470 + i) + 1)) = 14403863735183076498410693 := by
  have hc : boundaryPieceBlock 66557 9470 2 72 444 = 14403863735183076498410693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9471. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 705269793909283975570649071 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9472 through 9597.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (9472 + i + 1) *
      refinedSplineSample (66557 - (9472 + i) + 1)) = 1122209780447566259637203903 := by
  have hc : boundaryPieceBlock 66557 9472 126 73 444 = 1122209780447566259637203903 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9597. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 1827479574356850235207852974 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9598 through 9599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (9598 + i + 1) *
      refinedSplineSample (66557 - (9598 + i) + 1)) = 21155326824865692990627752 := by
  have hc : boundaryPieceBlock 66557 9598 2 73 443 = 21155326824865692990627752 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9599. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 1848634901181715928198480726 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9600 through 9725.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (9600 + i + 1) *
      refinedSplineSample (66557 - (9600 + i) + 1)) = 1526115485928868832092146215 := by
  have hc : boundaryPieceBlock 66557 9600 126 74 443 = 1526115485928868832092146215 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9725. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 3374750387110584760290626941 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9726 through 9727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (9726 + i + 1) *
      refinedSplineSample (66557 - (9726 + i) + 1)) = 27153617064075229521148572 := by
  have hc : boundaryPieceBlock 66557 9726 2 74 442 = 27153617064075229521148572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9727. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 3401904004174659989811775513 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9728 through 9853.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (9728 + i + 1) *
      refinedSplineSample (66557 - (9728 + i) + 1)) = 1878486497110516172226768309 := by
  have hc : boundaryPieceBlock 66557 9728 126 75 442 = 1878486497110516172226768309 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9853. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 5280390501285176162038543822 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9854 through 9855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (9854 + i + 1) *
      refinedSplineSample (66557 - (9854 + i) + 1)) = 32272289799325836884536518 := by
  have hc : boundaryPieceBlock 66557 9854 2 75 441 = 32272289799325836884536518 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9855. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 5312662791084501998923080340 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9856 through 9981.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (9856 + i + 1) *
      refinedSplineSample (66557 - (9856 + i) + 1)) = 2153900586165346201919161292 := by
  have hc : boundaryPieceBlock 66557 9856 126 76 441 = 2153900586165346201919161292 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9981. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 7466563377249848200842241632 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9982 through 9983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (9982 + i + 1) *
      refinedSplineSample (66557 - (9982 + i) + 1)) = 35786758476882082147773540 := by
  have hc : boundaryPieceBlock 66557 9982 2 76 440 = 35786758476882082147773540 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 9983. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 7502350135726730282990015172 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9984 through 10109.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (9984 + i + 1) *
      refinedSplineSample (66557 - (9984 + i) + 1)) = 2309762428389084830883331881 := by
  have hc : boundaryPieceBlock 66557 9984 126 77 440 = 2309762428389084830883331881 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10109. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 9812112564115815113873347053 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10110 through 10111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (10110 + i + 1) *
      refinedSplineSample (66557 - (10110 + i) + 1)) = 37138361014734312402803150 := by
  have hc : boundaryPieceBlock 66557 10110 2 77 439 = 37138361014734312402803150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10111. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 9849250925130549426276150203 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10112 through 10237.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (10112 + i + 1) *
      refinedSplineSample (66557 - (10112 + i) + 1)) = 2313958638708191422479679349 := by
  have hc : boundaryPieceBlock 66557 10112 126 78 439 = 2313958638708191422479679349 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10237. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 12163209563838740848755829552 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10238 through 10239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (10238 + i + 1) *
      refinedSplineSample (66557 - (10238 + i) + 1)) = 35915972995642567997960777 := by
  have hc : boundaryPieceBlock 66557 10238 2 78 438 = 35915972995642567997960777 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10239. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 12199125536834383416753790329 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10240 through 10365.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (10240 + i + 1) *
      refinedSplineSample (66557 - (10240 + i) + 1)) = 2164626543953327944035684676 := by
  have hc : boundaryPieceBlock 66557 10240 126 79 438 = 2164626543953327944035684676 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10365. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 14363752080787711360789475005 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10366 through 10367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (10366 + i + 1) *
      refinedSplineSample (66557 - (10366 + i) + 1)) = 32504036435867323018245182 := by
  have hc : boundaryPieceBlock 66557 10366 2 79 437 = 32504036435867323018245182 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 9344 through 10367. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 14396256117223578683807720187 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 9344 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_144 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66557 - (9344 + i) + 1)) = 14396256117223578683807720187 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
