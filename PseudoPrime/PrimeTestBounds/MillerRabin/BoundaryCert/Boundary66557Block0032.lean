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
/-- Verify the signed convolution on indices 2176 through 2301.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 28950830760982654149582367 := by
  have hc : boundaryPieceBlock 66557 2176 126 16 501 = 28950830760982654149582367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2302 through 2303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (2302 + i + 1) *
      refinedSplineSample (66557 - (2302 + i) + 1)) = 584763382722708468969066 := by
  have hc : boundaryPieceBlock 66557 2302 2 16 500 = 584763382722708468969066 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2303. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 29535594143705362618551433 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2304 through 2429.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (2304 + i + 1) *
      refinedSplineSample (66557 - (2304 + i) + 1)) = 42697099292371797832662025 := by
  have hc : boundaryPieceBlock 66557 2304 126 17 500 = 42697099292371797832662025 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2429. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 72232693436077160451213458 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2430 through 2431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (2430 + i + 1) *
      refinedSplineSample (66557 - (2430 + i) + 1)) = 760214797412666927790400 := by
  have hc : boundaryPieceBlock 66557 2430 2 17 499 = 760214797412666927790400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2431. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 72992908233489827379003858 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2432 through 2557.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (2432 + i + 1) *
      refinedSplineSample (66557 - (2432 + i) + 1)) = 52544626414148924093580329 := by
  have hc : boundaryPieceBlock 66557 2432 126 18 499 = 52544626414148924093580329 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2557. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 125537534647638751472584187 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2558 through 2559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (2558 + i + 1) *
      refinedSplineSample (66557 - (2558 + i) + 1)) = 901557733658283800570385 := by
  have hc : boundaryPieceBlock 66557 2558 2 18 498 = 901557733658283800570385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2559. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 126439092381297035273154572 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2560 through 2685.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (2560 + i + 1) *
      refinedSplineSample (66557 - (2560 + i) + 1)) = 60329648258531109057900090 := by
  have hc : boundaryPieceBlock 66557 2560 126 19 498 = 60329648258531109057900090 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2685. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 186768740639828144331054662 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2686 through 2687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (2686 + i + 1) *
      refinedSplineSample (66557 - (2686 + i) + 1)) = 1001204470407275267050926 := by
  have hc : boundaryPieceBlock 66557 2686 2 19 497 = 1001204470407275267050926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2687. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 187769945110235419598105588 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2688 through 2813.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (2688 + i + 1) *
      refinedSplineSample (66557 - (2688 + i) + 1)) = 63437292679418923313135684 := by
  have hc : boundaryPieceBlock 66557 2688 126 20 497 = 63437292679418923313135684 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2813. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 251207237789654342911241272 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2814 through 2815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (2814 + i + 1) *
      refinedSplineSample (66557 - (2814 + i) + 1)) = 993517378763236759568640 := by
  have hc : boundaryPieceBlock 66557 2814 2 20 496 = 993517378763236759568640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2815. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 252200755168417579670809912 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2816 through 2941.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (2816 + i + 1) *
      refinedSplineSample (66557 - (2816 + i) + 1)) = 59176703227793167454345186 := by
  have hc : boundaryPieceBlock 66557 2816 126 21 496 = 59176703227793167454345186 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2941. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 311377458396210747125155098 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2942 through 2943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (2942 + i + 1) *
      refinedSplineSample (66557 - (2942 + i) + 1)) = 867748369053145261423236 := by
  have hc : boundaryPieceBlock 66557 2942 2 21 495 = 867748369053145261423236 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 2943. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 312245206765263892386578334 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 2944 through 3069.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (2944 + i + 1) *
      refinedSplineSample (66557 - (2944 + i) + 1)) = 48239127065954729029736416 := by
  have hc : boundaryPieceBlock 66557 2944 126 22 495 = 48239127065954729029736416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3069. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 360484333831218621416314750 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3070 through 3071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (3070 + i + 1) *
      refinedSplineSample (66557 - (3070 + i) + 1)) = 655870264997850561206401 := by
  have hc : boundaryPieceBlock 66557 3070 2 22 494 = 655870264997850561206401 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3071. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 361140204096216471977521151 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3072 through 3197.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (3072 + i + 1) *
      refinedSplineSample (66557 - (3072 + i) + 1)) = 34775258635765325436503579 := by
  have hc : boundaryPieceBlock 66557 3072 126 23 494 = 34775258635765325436503579 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3197. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 395915462731981797414024730 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 3198 through 3199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (3198 + i + 1) *
      refinedSplineSample (66557 - (3198 + i) + 1)) = 440235258802134099598131 := by
  have hc : boundaryPieceBlock 66557 3198 2 23 493 = 440235258802134099598131 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 2176 through 3199. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 396355697990783931513622861 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 2176 through 3199.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_32 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (2176 + i + 1) *
      refinedSplineSample (66557 - (2176 + i) + 1)) = 396355697990783931513622861 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
