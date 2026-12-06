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
/-- Verify the signed convolution on indices 8320 through 8447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 167313771148140396173886270 := by
  have hc : boundaryPieceBlock 66559 8320 128 64 453 = 167313771148140396173886270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8448 through 8575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (8448 + i + 1) *
      refinedSplineSample (66559 - (8448 + i) + 1)) = -59918762992173384367140482 := by
  have hc : boundaryPieceBlock 66559 8448 128 65 452 = -59918762992173384367140482 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8575. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 107395008155967011806745788 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8576 through 8703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (8576 + i + 1) *
      refinedSplineSample (66559 - (8576 + i) + 1)) = -100997874339996958455092115 := by
  have hc : boundaryPieceBlock 66559 8576 128 66 451 = -100997874339996958455092115 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8703. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 6397133815970053351653673 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8704 through 8831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (8704 + i + 1) *
      refinedSplineSample (66559 - (8704 + i) + 1)) = -114593354627124127709759862 := by
  have hc : boundaryPieceBlock 66559 8704 128 67 450 = -114593354627124127709759862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8831. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = -108196220811154074358106189 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8832 through 8959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (8832 + i + 1) *
      refinedSplineSample (66559 - (8832 + i) + 1)) = -213511432608473804785342064 := by
  have hc : boundaryPieceBlock 66559 8832 128 68 449 = -213511432608473804785342064 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 8959. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = -321707653419627879143448253 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 8960 through 9087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (8960 + i + 1) *
      refinedSplineSample (66559 - (8960 + i) + 1)) = -191991511237100591174331853 := by
  have hc : boundaryPieceBlock 66559 8960 128 69 448 = -191991511237100591174331853 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9087. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = -513699164656728470317780106 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9088 through 9215.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (9088 + i + 1) *
      refinedSplineSample (66559 - (9088 + i) + 1)) = 3158705094649184280452303 := by
  have hc : boundaryPieceBlock 66559 9088 128 70 447 = 3158705094649184280452303 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9215. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = -510540459562079286037327803 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9216 through 9343.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (9216 + i + 1) *
      refinedSplineSample (66559 - (9216 + i) + 1)) = 300136851113741071265168459 := by
  have hc : boundaryPieceBlock 66559 9216 128 71 446 = 300136851113741071265168459 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9343. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = -210403608448338214772159344 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9344 through 9471.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (9344 + i + 1) *
      refinedSplineSample (66559 - (9344 + i) + 1)) = 705200926506398647220950554 := by
  have hc : boundaryPieceBlock 66559 9344 128 72 445 = 705200926506398647220950554 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9471. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 494797318058060432448791210 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9472 through 9599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (9472 + i + 1) *
      refinedSplineSample (66559 - (9472 + i) + 1)) = 1143253465549147195621808883 := by
  have hc : boundaryPieceBlock 66559 9472 128 73 444 = 1143253465549147195621808883 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9599. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 1638050783607207628070600093 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9600 through 9727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (9600 + i + 1) *
      refinedSplineSample (66559 - (9600 + i) + 1)) = 1553117440666896086576033870 := by
  have hc : boundaryPieceBlock 66559 9600 128 74 443 = 1553117440666896086576033870 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9727. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 3191168224274103714646633963 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9728 through 9855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (9728 + i + 1) *
      refinedSplineSample (66559 - (9728 + i) + 1)) = 1910572222421742676952092713 := by
  have hc : boundaryPieceBlock 66559 9728 128 75 442 = 1910572222421742676952092713 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9855. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 5101740446695846391598726676 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9856 through 9983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (9856 + i + 1) *
      refinedSplineSample (66559 - (9856 + i) + 1)) = 2189473549466049454144861698 := by
  have hc : boundaryPieceBlock 66559 9856 128 76 441 = 2189473549466049454144861698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 9983. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 7291213996161895845743588374 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 9984 through 10111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (9984 + i + 1) *
      refinedSplineSample (66559 - (9984 + i) + 1)) = 2346671646338952814892405361 := by
  have hc : boundaryPieceBlock 66559 9984 128 77 440 = 2346671646338952814892405361 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 10111. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 9637885642500848660635993735 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10112 through 10239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (10112 + i + 1) *
      refinedSplineSample (66559 - (10112 + i) + 1)) = 2349645177330252225645128485 := by
  have hc : boundaryPieceBlock 66559 10112 128 78 439 = 2349645177330252225645128485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 10239. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 11987530819831100886281122220 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 10240 through 10367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (10240 + i + 1) *
      refinedSplineSample (66559 - (10240 + i) + 1)) = 2196916056063590007112758459 := by
  have hc : boundaryPieceBlock 66559 10240 128 79 438 = 2196916056063590007112758459 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 8320 through 10367. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 14184446875894690893393880679 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 8320 through 10367.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_64 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (8320 + i + 1) *
      refinedSplineSample (66559 - (8320 + i) + 1)) = 14184446875894690893393880679 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
