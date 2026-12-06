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
/-- Verify the signed convolution on indices 49280 through 49405.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 64568254511174408236890058562 := by
  have hc : boundaryPieceBlock 66557 49280 126 384 133 = 64568254511174408236890058562 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49406 through 49407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (49406 + i + 1) *
      refinedSplineSample (66557 - (49406 + i) + 1)) = 1439722936692763891759070980 := by
  have hc : boundaryPieceBlock 66557 49406 2 384 132 = 1439722936692763891759070980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49407. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 66007977447867172128649129542 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49408 through 49533.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (49408 + i + 1) *
      refinedSplineSample (66557 - (49408 + i) + 1)) = 113829651967967579641809272356 := by
  have hc : boundaryPieceBlock 66557 49408 126 385 132 = 113829651967967579641809272356 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49533. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 179837629415834751770458401898 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49534 through 49535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (49534 + i + 1) *
      refinedSplineSample (66557 - (49534 + i) + 1)) = 2149669458932982073124375427 := by
  have hc : boundaryPieceBlock 66557 49534 2 385 131 = 2149669458932982073124375427 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49535. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 181987298874767733843582777325 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49536 through 49661.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (49536 + i + 1) *
      refinedSplineSample (66557 - (49536 + i) + 1)) = 154051644570573453028078581204 := by
  have hc : boundaryPieceBlock 66557 49536 126 386 131 = 154051644570573453028078581204 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49661. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 336038943445341186871661358529 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49662 through 49663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (49662 + i + 1) *
      refinedSplineSample (66557 - (49662 + i) + 1)) = 2716817148501270855900151385 := by
  have hc : boundaryPieceBlock 66557 49662 2 386 130 = 2716817148501270855900151385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49663. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 338755760593842457727561509914 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49664 through 49789.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (49664 + i + 1) *
      refinedSplineSample (66557 - (49664 + i) + 1)) = 185318014323064472813647197668 := by
  have hc : boundaryPieceBlock 66557 49664 126 387 130 = 185318014323064472813647197668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49789. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 524073774916906930541208707582 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49790 through 49791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (49790 + i + 1) *
      refinedSplineSample (66557 - (49790 + i) + 1)) = 3142736881933411049836862340 := by
  have hc : boundaryPieceBlock 66557 49790 2 387 129 = 3142736881933411049836862340 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49791. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 527216511798840341591045569922 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49792 through 49917.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (49792 + i + 1) *
      refinedSplineSample (66557 - (49792 + i) + 1)) = 207798211392695646333912307015 := by
  have hc : boundaryPieceBlock 66557 49792 126 388 129 = 207798211392695646333912307015 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49917. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 735014723191535987924957876937 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49918 through 49919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (49918 + i + 1) *
      refinedSplineSample (66557 - (49918 + i) + 1)) = 3431602150075057012704134686 := by
  have hc : boundaryPieceBlock 66557 49918 2 388 128 = 3431602150075057012704134686 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49919. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 738446325341611044937662011623 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49920 through 50045.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (49920 + i + 1) *
      refinedSplineSample (66557 - (49920 + i) + 1)) = 221912121230292098549147576783 := by
  have hc : boundaryPieceBlock 66557 49920 126 389 128 = 221912121230292098549147576783 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50045. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 960358446571903143486809588406 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50046 through 50047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (50046 + i + 1) *
      refinedSplineSample (66557 - (50046 + i) + 1)) = 3592450498984712791931049107 := by
  have hc : boundaryPieceBlock 66557 50046 2 389 127 = 3592450498984712791931049107 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50047. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 963950897070887856278740637513 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50048 through 50173.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (50048 + i + 1) *
      refinedSplineSample (66557 - (50048 + i) + 1)) = 228280822220775125587905059153 := by
  have hc : boundaryPieceBlock 66557 50048 126 390 127 = 228280822220775125587905059153 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50173. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1192231719291662981866645696666 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50174 through 50175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (50174 + i + 1) *
      refinedSplineSample (66557 - (50174 + i) + 1)) = 3635796554472756413218876504 := by
  have hc : boundaryPieceBlock 66557 50174 2 390 126 = 3635796554472756413218876504 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50175. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1195867515846135738279864573170 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50176 through 50301.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (50176 + i + 1) *
      refinedSplineSample (66557 - (50176 + i) + 1)) = 227651859466010813386960459086 := by
  have hc : boundaryPieceBlock 66557 50176 126 391 126 = 227651859466010813386960459086 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50301. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1423519375312146551666825032256 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50302 through 50303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (50302 + i + 1) *
      refinedSplineSample (66557 - (50302 + i) + 1)) = 3574869459914884312045873237 := by
  have hc : boundaryPieceBlock 66557 50302 2 391 125 = 3574869459914884312045873237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50303. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1427094244772061435978870905493 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66557 - (49280 + i) + 1)) = 1427094244772061435978870905493 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
