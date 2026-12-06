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
/-- Verify the signed convolution on indices 2176 through 2303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 29532709944026767442265825 := by
  have hc : boundaryPieceBlock 66559 2176 128 16 501 = 29532709944026767442265825 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2304 through 2431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (2304 + i + 1) *
      refinedSplineSample (66559 - (2304 + i) + 1)) = 43453070409593310725022264 := by
  have hc : boundaryPieceBlock 66559 2304 128 17 500 = 43453070409593310725022264 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2431. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 72985780353620078167288089 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2432 through 2559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (2432 + i + 1) *
      refinedSplineSample (66559 - (2432 + i) + 1)) = 53440965037317208884624907 := by
  have hc : boundaryPieceBlock 66559 2432 128 18 499 = 53440965037317208884624907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2559. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 126426745390937287051912996 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2560 through 2687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (2560 + i + 1) *
      refinedSplineSample (66559 - (2560 + i) + 1)) = 61324863672215829695654268 := by
  have hc : boundaryPieceBlock 66559 2560 128 19 498 = 61324863672215829695654268 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2687. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 187751609063153116747567264 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2688 through 2815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (2688 + i + 1) *
      refinedSplineSample (66559 - (2688 + i) + 1)) = 64424518294206289455594121 := by
  have hc : boundaryPieceBlock 66559 2688 128 20 497 = 64424518294206289455594121 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2815. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 252176127357359406203161385 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2816 through 2943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (2816 + i + 1) *
      refinedSplineSample (66559 - (2816 + i) + 1)) = 60038588175310018463939382 := by
  have hc : boundaryPieceBlock 66559 2816 128 21 496 = 60038588175310018463939382 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2943. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 312214715532669424667100767 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2944 through 3071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (2944 + i + 1) *
      refinedSplineSample (66559 - (2944 + i) + 1)) = 48890222672228709147369489 := by
  have hc : boundaryPieceBlock 66559 2944 128 22 495 = 48890222672228709147369489 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3071. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 361104938204898133814470256 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3072 through 3199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (3072 + i + 1) *
      refinedSplineSample (66559 - (3072 + i) + 1)) = 35212055058675798525673442 := by
  have hc : boundaryPieceBlock 66559 3072 128 23 494 = 35212055058675798525673442 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3199. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 396316993263573932340143698 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3200 through 3327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (3200 + i + 1) *
      refinedSplineSample (66559 - (3200 + i) + 1)) = 18508363426651159013742770 := by
  have hc : boundaryPieceBlock 66559 3200 128 24 493 = 18508363426651159013742770 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3327. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 414825356690225091353886468 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3328 through 3455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (3328 + i + 1) *
      refinedSplineSample (66559 - (3328 + i) + 1)) = -3041519540441952418145778 := by
  have hc : boundaryPieceBlock 66559 3328 128 25 492 = -3041519540441952418145778 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3455. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 411783837149783138935740690 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3456 through 3583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (3456 + i + 1) *
      refinedSplineSample (66559 - (3456 + i) + 1)) = -27801016555153001682003549 := by
  have hc : boundaryPieceBlock 66559 3456 128 26 491 = -27801016555153001682003549 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3583. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 383982820594630137253737141 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3584 through 3711.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (3584 + i + 1) *
      refinedSplineSample (66559 - (3584 + i) + 1)) = -55913509103356011895675971 := by
  have hc : boundaryPieceBlock 66559 3584 128 27 490 = -55913509103356011895675971 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3711. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 328069311491274125358061170 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3712 through 3839.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (3712 + i + 1) *
      refinedSplineSample (66559 - (3712 + i) + 1)) = -82799918216230320930304983 := by
  have hc : boundaryPieceBlock 66559 3712 128 28 489 = -82799918216230320930304983 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3839. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 245269393275043804427756187 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3840 through 3967.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (3840 + i + 1) *
      refinedSplineSample (66559 - (3840 + i) + 1)) = -100248559650319944013116899 := by
  have hc : boundaryPieceBlock 66559 3840 128 29 488 = -100248559650319944013116899 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3967. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 145020833624723860414639288 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3968 through 4095.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (3968 + i + 1) *
      refinedSplineSample (66559 - (3968 + i) + 1)) = -107633731383792579275705048 := by
  have hc : boundaryPieceBlock 66559 3968 128 30 487 = -107633731383792579275705048 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 4095. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = 37387102240931281138934240 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 4096 through 4223.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (4096 + i + 1) *
      refinedSplineSample (66559 - (4096 + i) + 1)) = -107867288641691004550076249 := by
  have hc : boundaryPieceBlock 66559 4096 128 31 486 = -107867288641691004550076249 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 4223. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = -70480186400759723411142009 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 2176 through 4223.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_16 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66559 - (2176 + i) + 1)) = -70480186400759723411142009 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
