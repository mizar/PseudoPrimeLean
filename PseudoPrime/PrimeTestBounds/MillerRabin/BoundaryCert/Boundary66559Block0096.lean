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
/-- Verify the signed convolution on indices 12416 through 12543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 13084209097512160976663495537 := by
  have hc : boundaryPieceBlock 66559 12416 128 96 421 = 13084209097512160976663495537 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12544 through 12671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (12544 + i + 1) *
      refinedSplineSample (66559 - (12544 + i) + 1)) = 13708201456923486289095419022 := by
  have hc : boundaryPieceBlock 66559 12544 128 97 420 = 13708201456923486289095419022 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12671. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 26792410554435647265758914559 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12672 through 12799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (12672 + i + 1) *
      refinedSplineSample (66559 - (12672 + i) + 1)) = 13774183704100409813334963169 := by
  have hc : boundaryPieceBlock 66559 12672 128 98 419 = 13774183704100409813334963169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12799. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 40566594258536057079093877728 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12800 through 12927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (12800 + i + 1) *
      refinedSplineSample (66559 - (12800 + i) + 1)) = 13206533859912111924531067443 := by
  have hc : boundaryPieceBlock 66559 12800 128 99 418 = 13206533859912111924531067443 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12927. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 53773128118448169003624945171 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12928 through 13055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (12928 + i + 1) *
      refinedSplineSample (66559 - (12928 + i) + 1)) = 11949432449810120878400527567 := by
  have hc : boundaryPieceBlock 66559 12928 128 100 417 = 11949432449810120878400527567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13055. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 65722560568258289882025472738 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13056 through 13183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (13056 + i + 1) *
      refinedSplineSample (66559 - (13056 + i) + 1)) = 9971569416086891976272031216 := by
  have hc : boundaryPieceBlock 66559 13056 128 101 416 = 9971569416086891976272031216 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13183. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 75694129984345181858297503954 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13184 through 13311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (13184 + i + 1) *
      refinedSplineSample (66559 - (13184 + i) + 1)) = 7315948838131126690684420210 := by
  have hc : boundaryPieceBlock 66559 13184 128 102 415 = 7315948838131126690684420210 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13311. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 83010078822476308548981924164 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13312 through 13439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (13312 + i + 1) *
      refinedSplineSample (66559 - (13312 + i) + 1)) = 4108387619240863291198455318 := by
  have hc : boundaryPieceBlock 66559 13312 128 103 414 = 4108387619240863291198455318 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13439. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 87118466441717171840180379482 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13440 through 13567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (13440 + i + 1) *
      refinedSplineSample (66559 - (13440 + i) + 1)) = 530721935910054725030078924 := by
  have hc : boundaryPieceBlock 66559 13440 128 104 413 = 530721935910054725030078924 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13567. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 87649188377627226565210458406 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13568 through 13695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (13568 + i + 1) *
      refinedSplineSample (66559 - (13568 + i) + 1)) = -3164479724583398507474893572 := by
  have hc : boundaryPieceBlock 66559 13568 128 105 412 = -3164479724583398507474893572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13695. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 84484708653043828057735564834 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13696 through 13823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (13696 + i + 1) *
      refinedSplineSample (66559 - (13696 + i) + 1)) = -6663965029724873024472068183 := by
  have hc : boundaryPieceBlock 66559 13696 128 106 411 = -6663965029724873024472068183 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13823. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 77820743623318955033263496651 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13824 through 13951.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (13824 + i + 1) *
      refinedSplineSample (66559 - (13824 + i) + 1)) = -9609918785280039721619605530 := by
  have hc : boundaryPieceBlock 66559 13824 128 107 410 = -9609918785280039721619605530 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13951. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 68210824838038915311643891121 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13952 through 14079.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (13952 + i + 1) *
      refinedSplineSample (66559 - (13952 + i) + 1)) = -11591905132205257466600576679 := by
  have hc : boundaryPieceBlock 66559 13952 128 108 409 = -11591905132205257466600576679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 14079. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 56618919705833657845043314442 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14080 through 14207.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (14080 + i + 1) *
      refinedSplineSample (66559 - (14080 + i) + 1)) = -12184875366876283120764886643 := by
  have hc : boundaryPieceBlock 66559 14080 128 109 408 = -12184875366876283120764886643 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 14207. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 44434044338957374724278427799 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14208 through 14335.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (14208 + i + 1) *
      refinedSplineSample (66559 - (14208 + i) + 1)) = -10987959615910958195287690178 := by
  have hc : boundaryPieceBlock 66559 14208 128 110 407 = -10987959615910958195287690178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 14335. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 33446084723046416528990737621 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 14336 through 14463.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (14336 + i + 1) *
      refinedSplineSample (66559 - (14336 + i) + 1)) = -7640736626101511084698967000 := by
  have hc : boundaryPieceBlock 66559 14336 128 111 406 = -7640736626101511084698967000 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 14463. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 25805348096944905444291770621 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 12416 through 14463.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_96 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66559 - (12416 + i) + 1)) = 25805348096944905444291770621 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
