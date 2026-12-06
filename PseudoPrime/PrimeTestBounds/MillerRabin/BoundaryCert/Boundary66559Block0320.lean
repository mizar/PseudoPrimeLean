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

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41088 through 41215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 41234408594602486862497376410370 := by
  have hc : boundaryPieceBlock 66559 41088 128 320 197 = 41234408594602486862497376410370 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41216 through 41343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (41216 + i + 1) *
      refinedSplineSample (66559 - (41216 + i) + 1)) = 39719997551718660665512006210603 := by
  have hc : boundaryPieceBlock 66559 41216 128 321 196 = 39719997551718660665512006210603 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41343. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 80954406146321147528009382620973 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41344 through 41471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (41344 + i + 1) *
      refinedSplineSample (66559 - (41344 + i) + 1)) = 38199152752231423065058806219957 := by
  have hc : boundaryPieceBlock 66559 41344 128 322 195 = 38199152752231423065058806219957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41471. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 119153558898552570593068188840930 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41472 through 41599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (41472 + i + 1) *
      refinedSplineSample (66559 - (41472 + i) + 1)) = 36673936179922214379649216508765 := by
  have hc : boundaryPieceBlock 66559 41472 128 323 194 = 36673936179922214379649216508765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41599. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 155827495078474784972717405349695 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41600 through 41727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (41600 + i + 1) *
      refinedSplineSample (66559 - (41600 + i) + 1)) = 35146600718331024453730224258239 := by
  have hc : boundaryPieceBlock 66559 41600 128 324 193 = 35146600718331024453730224258239 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41727. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 190974095796805809426447629607934 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41728 through 41855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (41728 + i + 1) *
      refinedSplineSample (66559 - (41728 + i) + 1)) = 33619600721138315432883371359753 := by
  have hc : boundaryPieceBlock 66559 41728 128 325 192 = 33619600721138315432883371359753 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41855. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 224593696517944124859331000967687 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41856 through 41983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (41856 + i + 1) *
      refinedSplineSample (66559 - (41856 + i) + 1)) = 32095549962436616419864752258846 := by
  have hc : boundaryPieceBlock 66559 41856 128 326 191 = 32095549962436616419864752258846 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 41983. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 256689246480380741279195753226533 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41984 through 42111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (41984 + i + 1) *
      refinedSplineSample (66559 - (41984 + i) + 1)) = 30577179537604561030440073757932 := by
  have hc : boundaryPieceBlock 66559 41984 128 327 190 = 30577179537604561030440073757932 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42111. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 287266426017985302309635826984465 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42112 through 42239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (42112 + i + 1) *
      refinedSplineSample (66559 - (42112 + i) + 1)) = 29067335000671985947431633386904 := by
  have hc : boundaryPieceBlock 66559 42112 128 328 189 = 29067335000671985947431633386904 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42239. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 316333761018657288257067460371369 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42240 through 42367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (42240 + i + 1) *
      refinedSplineSample (66559 - (42240 + i) + 1)) = 27568971547712612464139595173298 := by
  have hc : boundaryPieceBlock 66559 42240 128 329 188 = 27568971547712612464139595173298 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42367. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 343902732566369900721207055544667 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42368 through 42495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (42368 + i + 1) *
      refinedSplineSample (66559 - (42368 + i) + 1)) = 26085117552289326569451929860484 := by
  have hc : boundaryPieceBlock 66559 42368 128 330 187 = 26085117552289326569451929860484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42495. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 369987850118659227290658985405151 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42496 through 42623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (42496 + i + 1) *
      refinedSplineSample (66559 - (42496 + i) + 1)) = 24618819319827863445064862366510 := by
  have hc : boundaryPieceBlock 66559 42496 128 331 186 = 24618819319827863445064862366510 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42623. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 394606669438487090735723847771661 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42624 through 42751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (42624 + i + 1) *
      refinedSplineSample (66559 - (42624 + i) + 1)) = 23173116205937455130892421957003 := by
  have hc : boundaryPieceBlock 66559 42624 128 332 185 = 23173116205937455130892421957003 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42751. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 417779785644424545866616269728664 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42752 through 42879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (42752 + i + 1) *
      refinedSplineSample (66559 - (42752 + i) + 1)) = 21751032071433132313551398301392 := by
  have hc : boundaryPieceBlock 66559 42752 128 333 184 = 21751032071433132313551398301392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 42879. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 439530817715857678180167668030056 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 42880 through 43007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (42880 + i + 1) *
      refinedSplineSample (66559 - (42880 + i) + 1)) = 20355538851178596733802288442957 := by
  have hc : boundaryPieceBlock 66559 42880 128 334 183 = 20355538851178596733802288442957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 43007. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 459886356567036274913969956473013 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 43008 through 43135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (43008 + i + 1) *
      refinedSplineSample (66559 - (43008 + i) + 1)) = 18989523126591556382716370581759 := by
  have hc : boundaryPieceBlock 66559 43008 128 335 182 = 18989523126591556382716370581759 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 41088 through 43135. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 478875879693627831296686327054772 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 41088 through 43135.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_320 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (41088 + i + 1) *
      refinedSplineSample (66559 - (41088 + i) + 1)) = 478875879693627831296686327054772 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
