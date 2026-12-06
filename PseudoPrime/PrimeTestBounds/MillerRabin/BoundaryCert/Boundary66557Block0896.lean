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
/-- Verify the signed convolution on indices 57472 through 57597.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -190380833919399879518939521 := by
  have hc : boundaryPieceBlock 66557 57472 126 448 69 = -190380833919399879518939521 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57598 through 57599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (57598 + i + 1) *
      refinedSplineSample (66557 - (57598 + i) + 1)) = -3965409327404291602400035 := by
  have hc : boundaryPieceBlock 66557 57598 2 448 68 = -3965409327404291602400035 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57599. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -194346243246804171121339556 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57600 through 57725.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (57600 + i + 1) *
      refinedSplineSample (66557 - (57600 + i) + 1)) = -209566875244446294473016270 := by
  have hc : boundaryPieceBlock 66557 57600 126 449 68 = -209566875244446294473016270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57725. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -403913118491250465594355826 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57726 through 57727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (57726 + i + 1) *
      refinedSplineSample (66557 - (57726 + i) + 1)) = -2408142683280532540413741 := by
  have hc : boundaryPieceBlock 66557 57726 2 449 67 = -2408142683280532540413741 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57727. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -406321261174530998134769567 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57728 through 57853.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (57728 + i + 1) *
      refinedSplineSample (66557 - (57728 + i) + 1)) = -112196403049924725322167450 := by
  have hc : boundaryPieceBlock 66557 57728 126 450 67 = -112196403049924725322167450 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57853. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -518517664224455723456937017 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57854 through 57855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (57854 + i + 1) *
      refinedSplineSample (66557 - (57854 + i) + 1)) = -1329147281913048343837863 := by
  have hc : boundaryPieceBlock 66557 57854 2 450 66 = -1329147281913048343837863 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57855. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -519846811506368771800774880 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57856 through 57981.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (57856 + i + 1) *
      refinedSplineSample (66557 - (57856 + i) + 1)) = -99678590578374186477719021 := by
  have hc : boundaryPieceBlock 66557 57856 126 451 66 = -99678590578374186477719021 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57981. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -619525402084742958278493901 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57982 through 57983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (57982 + i + 1) *
      refinedSplineSample (66557 - (57982 + i) + 1)) = -1741073712205367525300550 := by
  have hc : boundaryPieceBlock 66557 57982 2 451 65 = -1741073712205367525300550 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57983. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -621266475796948325803794451 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57984 through 58109.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (57984 + i + 1) *
      refinedSplineSample (66557 - (57984 + i) + 1)) = -58183541075640859204735709 := by
  have hc : boundaryPieceBlock 66557 57984 126 452 65 = -58183541075640859204735709 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58109. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -679450016872589185008530160 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58110 through 58111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (58110 + i + 1) *
      refinedSplineSample (66557 - (58110 + i) + 1)) = 334582549162500359876686 := by
  have hc : boundaryPieceBlock 66557 58110 2 452 64 = 334582549162500359876686 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58111. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -679115434323426684648653474 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58112 through 58237.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (58112 + i + 1) *
      refinedSplineSample (66557 - (58112 + i) + 1)) = 166995528228094281466054900 := by
  have hc : boundaryPieceBlock 66557 58112 126 453 64 = 166995528228094281466054900 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58237. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -512119906095332403182598574 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58238 through 58239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (58238 + i + 1) *
      refinedSplineSample (66557 - (58238 + i) + 1)) = 5045473250086412795142423 := by
  have hc : boundaryPieceBlock 66557 58238 2 453 63 = 5045473250086412795142423 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58239. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -507074432845245990387456151 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58240 through 58365.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (58240 + i + 1) *
      refinedSplineSample (66557 - (58240 + i) + 1)) = 426897978414179802783019205 := by
  have hc : boundaryPieceBlock 66557 58240 126 454 63 = 426897978414179802783019205 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58365. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -80176454431066187604436946 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58366 through 58367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (58366 + i + 1) *
      refinedSplineSample (66557 - (58366 + i) + 1)) = 8159322451402745522393860 := by
  have hc : boundaryPieceBlock 66557 58366 2 454 62 = 8159322451402745522393860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58367. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = -72017131979663442082043086 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58368 through 58493.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (58368 + i + 1) *
      refinedSplineSample (66557 - (58368 + i) + 1)) = 540939144708710055040207240 := by
  have hc : boundaryPieceBlock 66557 58368 126 455 62 = 540939144708710055040207240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58493. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = 468922012729046612958164154 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58494 through 58495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (58494 + i + 1) *
      refinedSplineSample (66557 - (58494 + i) + 1)) = 8839864753052060532938724 := by
  have hc : boundaryPieceBlock 66557 58494 2 455 61 = 8839864753052060532938724 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58495. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = 477761877482098673491102878 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66557 - (57472 + i) + 1)) = 477761877482098673491102878 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
