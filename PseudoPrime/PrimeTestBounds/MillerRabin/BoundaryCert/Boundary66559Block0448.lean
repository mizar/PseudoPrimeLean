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
/-- Verify the signed convolution on indices 57472 through 57599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -191991511237100591174331853 := by
  have hc : boundaryPieceBlock 66559 57472 128 448 69 = -191991511237100591174331853 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57600 through 57727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (57600 + i + 1) *
      refinedSplineSample (66559 - (57600 + i) + 1)) = -213511432608473804785342064 := by
  have hc : boundaryPieceBlock 66559 57600 128 449 68 = -213511432608473804785342064 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57727. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -405502943845574395959673917 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57728 through 57855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (57728 + i + 1) *
      refinedSplineSample (66559 - (57728 + i) + 1)) = -114593354627124127709759862 := by
  have hc : boundaryPieceBlock 66559 57728 128 450 67 = -114593354627124127709759862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57855. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -520096298472698523669433779 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57856 through 57983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (57856 + i + 1) *
      refinedSplineSample (66559 - (57856 + i) + 1)) = -100997874339996958455092115 := by
  have hc : boundaryPieceBlock 66559 57856 128 451 66 = -100997874339996958455092115 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57983. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -621094172812695482124525894 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57984 through 58111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (57984 + i + 1) *
      refinedSplineSample (66559 - (57984 + i) + 1)) = -59918762992173384367140482 := by
  have hc : boundaryPieceBlock 66559 57984 128 452 65 = -59918762992173384367140482 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58111. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -681012935804868866491666376 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58112 through 58239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (58112 + i + 1) *
      refinedSplineSample (66559 - (58112 + i) + 1)) = 167313771148140396173886270 := by
  have hc : boundaryPieceBlock 66559 58112 128 453 64 = 167313771148140396173886270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58239. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -513699164656728470317780106 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58240 through 58367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (58240 + i + 1) *
      refinedSplineSample (66559 - (58240 + i) + 1)) = 431901274249686285504328287 := by
  have hc : boundaryPieceBlock 66559 58240 128 454 63 = 431901274249686285504328287 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58367. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = -81797890407042184813451819 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58368 through 58495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (58368 + i + 1) *
      refinedSplineSample (66559 - (58368 + i) + 1)) = 549044850397458356767303434 := by
  have hc : boundaryPieceBlock 66559 58368 128 455 62 = 549044850397458356767303434 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58495. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 467246959990416171953851615 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58496 through 58623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66559 - (58496 + i) + 1)) = 599790814339349866963724511 := by
  have hc : boundaryPieceBlock 66559 58496 128 456 61 = 599790814339349866963724511 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58623. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 1067037774329766038917576126 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58624 through 58751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (58624 + i + 1) *
      refinedSplineSample (66559 - (58624 + i) + 1)) = 598022887787779649980484558 := by
  have hc : boundaryPieceBlock 66559 58624 128 457 60 = 598022887787779649980484558 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58751. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 1665060662117545688898060684 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58752 through 58879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (58752 + i + 1) *
      refinedSplineSample (66559 - (58752 + i) + 1)) = 535377635661605917494565692 := by
  have hc : boundaryPieceBlock 66559 58752 128 458 59 = 535377635661605917494565692 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58879. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 2200438297779151606392626376 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58880 through 59007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (58880 + i + 1) *
      refinedSplineSample (66559 - (58880 + i) + 1)) = 458624604075688255415299265 := by
  have hc : boundaryPieceBlock 66559 58880 128 459 58 = 458624604075688255415299265 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 59007. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 2659062901854839861807925641 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59008 through 59135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (59008 + i + 1) *
      refinedSplineSample (66559 - (59008 + i) + 1)) = 362508313459794866472286357 := by
  have hc : boundaryPieceBlock 66559 59008 128 460 57 = 362508313459794866472286357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 59135. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3021571215314634728280211998 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59136 through 59263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (59136 + i + 1) *
      refinedSplineSample (66559 - (59136 + i) + 1)) = 281392508487018777722328509 := by
  have hc : boundaryPieceBlock 66559 59136 128 461 56 = 281392508487018777722328509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 59263. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3302963723801653506002540507 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59264 through 59391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (59264 + i + 1) *
      refinedSplineSample (66559 - (59264 + i) + 1)) = 197371246421693482007331817 := by
  have hc : boundaryPieceBlock 66559 59264 128 462 55 = 197371246421693482007331817 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 59391. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3500334970223346988009872324 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59392 through 59519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (59392 + i + 1) *
      refinedSplineSample (66559 - (59392 + i) + 1)) = 108884535460693570657384666 := by
  have hc : boundaryPieceBlock 66559 59392 128 463 54 = 108884535460693570657384666 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 59519. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3609219505684040558667256990 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 57472 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_448 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66559 - (57472 + i) + 1)) = 3609219505684040558667256990 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
