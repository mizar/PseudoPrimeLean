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
/-- Verify the signed convolution on indices 61568 through 61695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = 129837939181968200723850753 := by
  have hc : boundaryPieceBlock 66559 61568 128 480 37 = 129837939181968200723850753 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61696 through 61823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (61696 + i + 1) *
      refinedSplineSample (66559 - (61696 + i) + 1)) = 82907547763850940321641925 := by
  have hc : boundaryPieceBlock 66559 61696 128 481 36 = 82907547763850940321641925 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61823. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = 212745486945819141045492678 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61824 through 61951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (61824 + i + 1) *
      refinedSplineSample (66559 - (61824 + i) + 1)) = 29233630964524988382339899 := by
  have hc : boundaryPieceBlock 66559 61824 128 482 35 = 29233630964524988382339899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 61951. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = 241979117910344129427832577 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61952 through 62079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (61952 + i + 1) *
      refinedSplineSample (66559 - (61952 + i) + 1)) = -23862531723508532776282414 := by
  have hc : boundaryPieceBlock 66559 61952 128 483 34 = -23862531723508532776282414 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62079. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = 218116586186835596651550163 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62080 through 62207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (62080 + i + 1) *
      refinedSplineSample (66559 - (62080 + i) + 1)) = -68214678866108929870522058 := by
  have hc : boundaryPieceBlock 66559 62080 128 484 33 = -68214678866108929870522058 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62207. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = 149901907320726666781028105 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62208 through 62335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (62208 + i + 1) *
      refinedSplineSample (66559 - (62208 + i) + 1)) = -96642031685824787335502929 := by
  have hc : boundaryPieceBlock 66559 62208 128 485 32 = -96642031685824787335502929 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62335. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = 53259875634901879445525176 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62336 through 62463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (62336 + i + 1) *
      refinedSplineSample (66559 - (62336 + i) + 1)) = -107867288641691004550076249 := by
  have hc : boundaryPieceBlock 66559 62336 128 486 31 = -107867288641691004550076249 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62463. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -54607413006789125104551073 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62464 through 62591.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (62464 + i + 1) *
      refinedSplineSample (66559 - (62464 + i) + 1)) = -107633731383792579275705048 := by
  have hc : boundaryPieceBlock 66559 62464 128 487 30 = -107633731383792579275705048 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62591. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -162241144390581704380256121 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62592 through 62719.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (62592 + i + 1) *
      refinedSplineSample (66559 - (62592 + i) + 1)) = -100248559650319944013116899 := by
  have hc : boundaryPieceBlock 66559 62592 128 488 29 = -100248559650319944013116899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62719. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -262489704040901648393373020 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62720 through 62847.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (62720 + i + 1) *
      refinedSplineSample (66559 - (62720 + i) + 1)) = -82799918216230320930304983 := by
  have hc : boundaryPieceBlock 66559 62720 128 489 28 = -82799918216230320930304983 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62847. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -345289622257131969323678003 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62848 through 62975.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (62848 + i + 1) *
      refinedSplineSample (66559 - (62848 + i) + 1)) = -55913509103356011895675971 := by
  have hc : boundaryPieceBlock 66559 62848 128 490 27 = -55913509103356011895675971 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 62975. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -401203131360487981219353974 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 62976 through 63103.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (62976 + i + 1) *
      refinedSplineSample (66559 - (62976 + i) + 1)) = -27801016555153001682003549 := by
  have hc : boundaryPieceBlock 66559 62976 128 491 26 = -27801016555153001682003549 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 63103. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -429004147915640982901357523 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63104 through 63231.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (63104 + i + 1) *
      refinedSplineSample (66559 - (63104 + i) + 1)) = -3041519540441952418145778 := by
  have hc : boundaryPieceBlock 66559 63104 128 492 25 = -3041519540441952418145778 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 63231. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -432045667456082935319503301 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63232 through 63359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (63232 + i + 1) *
      refinedSplineSample (66559 - (63232 + i) + 1)) = 18508363426651159013742770 := by
  have hc : boundaryPieceBlock 66559 63232 128 493 24 = 18508363426651159013742770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 63359. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -413537304029431776305760531 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63360 through 63487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (63360 + i + 1) *
      refinedSplineSample (66559 - (63360 + i) + 1)) = 35212055058675798525673442 := by
  have hc : boundaryPieceBlock 66559 63360 128 494 23 = 35212055058675798525673442 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 63487. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -378325248970755977780087089 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63488 through 63615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (63488 + i + 1) *
      refinedSplineSample (66559 - (63488 + i) + 1)) = 48890222672228709147369489 := by
  have hc : boundaryPieceBlock 66559 63488 128 495 22 = 48890222672228709147369489 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 61568 through 63615. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -329435026298527268632717600 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 61568 through 63615.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_480 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (61568 + i + 1) *
      refinedSplineSample (66559 - (61568 + i) + 1)) = -329435026298527268632717600 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
