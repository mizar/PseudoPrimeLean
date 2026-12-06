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
/-- Verify the signed convolution on indices 18560 through 18685.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -892094927338782519677253830545 := by
  have hc : boundaryPieceBlock 66557 18560 126 144 373 = -892094927338782519677253830545 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18686 through 18687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (18686 + i + 1) *
      refinedSplineSample (66557 - (18686 + i) + 1)) = -14891864967098228868918819443 := by
  have hc : boundaryPieceBlock 66557 18686 2 144 372 = -14891864967098228868918819443 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18687. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -906986792305880748546172649988 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18688 through 18813.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (18688 + i + 1) *
      refinedSplineSample (66557 - (18688 + i) + 1)) = -982016018251546310913205362853 := by
  have hc : boundaryPieceBlock 66557 18688 126 145 372 = -982016018251546310913205362853 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18813. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -1889002810557427059459378012841 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18814 through 18815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (18814 + i + 1) *
      refinedSplineSample (66557 - (18814 + i) + 1)) = -16261548008536541665499097301 := by
  have hc : boundaryPieceBlock 66557 18814 2 145 371 = -16261548008536541665499097301 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18815. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -1905264358565963601124877110142 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18816 through 18941.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (18816 + i + 1) *
      refinedSplineSample (66557 - (18816 + i) + 1)) = -1063858349069199337769436693385 := by
  have hc : boundaryPieceBlock 66557 18816 126 146 371 = -1063858349069199337769436693385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18941. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -2969122707635162938894313803527 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18942 through 18943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (18942 + i + 1) *
      refinedSplineSample (66557 - (18942 + i) + 1)) = -17483310074953134037310388830 := by
  have hc : boundaryPieceBlock 66557 18942 2 146 370 = -17483310074953134037310388830 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18943. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -2986606017710116072931624192357 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18944 through 19069.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (18944 + i + 1) *
      refinedSplineSample (66557 - (18944 + i) + 1)) = -1135116197468813769684454308081 := by
  have hc : boundaryPieceBlock 66557 18944 126 147 370 = -1135116197468813769684454308081 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19069. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -4121722215178929842616078500438 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19070 through 19071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (19070 + i + 1) *
      refinedSplineSample (66557 - (19070 + i) + 1)) = -18516789515039435107305107344 := by
  have hc : boundaryPieceBlock 66557 19070 2 147 369 = -18516789515039435107305107344 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19071. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -4140239004693969277723383607782 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19072 through 19197.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (19072 + i + 1) *
      refinedSplineSample (66557 - (19072 + i) + 1)) = -1193214737960220129860344979226 := by
  have hc : boundaryPieceBlock 66557 19072 126 148 369 = -1193214737960220129860344979226 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19197. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -5333453742654189407583728587008 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19198 through 19199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (19198 + i + 1) *
      refinedSplineSample (66557 - (19198 + i) + 1)) = -19320674069139776307525574132 := by
  have hc : boundaryPieceBlock 66557 19198 2 148 368 = -19320674069139776307525574132 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19199. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -5352774416723329183891254161140 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19200 through 19325.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (19200 + i + 1) *
      refinedSplineSample (66557 - (19200 + i) + 1)) = -1235533892034737145229225678275 := by
  have hc : boundaryPieceBlock 66557 19200 126 149 368 = -1235533892034737145229225678275 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19325. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -6588308308758066329120479839415 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19326 through 19327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (19326 + i + 1) *
      refinedSplineSample (66557 - (19326 + i) + 1)) = -19853173307060901847158030520 := by
  have hc : boundaryPieceBlock 66557 19326 2 149 367 = -19853173307060901847158030520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19327. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -6608161482065127230967637869935 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19328 through 19453.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (19328 + i + 1) *
      refinedSplineSample (66557 - (19328 + i) + 1)) = -1259437119358054217512301983632 := by
  have hc : boundaryPieceBlock 66557 19328 126 150 367 = -1259437119358054217512301983632 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19453. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -7867598601423181448479939853567 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19454 through 19455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (19454 + i + 1) *
      refinedSplineSample (66557 - (19454 + i) + 1)) = -20072420134165068012373200989 := by
  have hc : boundaryPieceBlock 66557 19454 2 150 366 = -20072420134165068012373200989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19455. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -7887671021557346516492313054556 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19456 through 19581.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (19456 + i + 1) *
      refinedSplineSample (66557 - (19456 + i) + 1)) = -1262286089380866660581278919233 := by
  have hc : boundaryPieceBlock 66557 19456 126 151 366 = -1262286089380866660581278919233 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19581. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -9149957110938213177073591973789 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19582 through 19583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (19582 + i + 1) *
      refinedSplineSample (66557 - (19582 + i) + 1)) = -19936558969561485933838058100 := by
  have hc : boundaryPieceBlock 66557 19582 2 151 365 = -19936558969561485933838058100 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19583. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -9169893669907774663007430031889 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66557 - (18560 + i) + 1)) = -9169893669907774663007430031889 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
