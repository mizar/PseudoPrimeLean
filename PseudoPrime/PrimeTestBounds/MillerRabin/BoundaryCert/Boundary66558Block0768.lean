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

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49280 through 49406.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 64859939240947954022045618436 := by
  have hc : boundaryPieceBlock 66558 49280 127 384 133 = 64859939240947954022045618436 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49407 through 49407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (49407 + i + 1) *
      refinedSplineSample (66558 - (49407 + i) + 1)) = 718299855820922755230636065 := by
  have hc : boundaryPieceBlock 66558 49407 1 384 132 = 718299855820922755230636065 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49407. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 65578239096768876777276254501 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49408 through 49534.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (49408 + i + 1) *
      refinedSplineSample (66558 - (49408 + i) + 1)) = 114545468358553404878880085673 := by
  have hc : boundaryPieceBlock 66558 49408 127 385 132 = 114545468358553404878880085673 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49534. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 180123707455322281656156340174 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49535 through 49535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (49535 + i + 1) *
      refinedSplineSample (66558 - (49535 + i) + 1)) = 1073535893466240366130326982 := by
  have hc : boundaryPieceBlock 66558 49535 1 385 131 = 1073535893466240366130326982 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49535. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 181197243348788522022286667156 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49536 through 49662.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (49536 + i + 1) *
      refinedSplineSample (66558 - (49536 + i) + 1)) = 155120191110890867680582705847 := by
  have hc : boundaryPieceBlock 66558 49536 127 386 131 = 155120191110890867680582705847 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49662. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 336317434459679389702869373003 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49663 through 49663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (49663 + i + 1) *
      refinedSplineSample (66558 - (49663 + i) + 1)) = 1357374247398129417910277202 := by
  have hc : boundaryPieceBlock 66558 49663 1 386 130 = 1357374247398129417910277202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49663. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 337674808707077519120779650205 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49664 through 49790.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (49664 + i + 1) *
      refinedSplineSample (66558 - (49664 + i) + 1)) = 186668334379227350621319863134 := by
  have hc : boundaryPieceBlock 66558 49664 127 387 130 = 186668334379227350621319863134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49790. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 524343143086304869742099513339 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49791 through 49791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (49791 + i + 1) *
      refinedSplineSample (66558 - (49791 + i) + 1)) = 1570597219289770856072802630 := by
  have hc : boundaryPieceBlock 66558 49791 1 387 129 = 1570597219289770856072802630 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49791. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 525913740305594640598172315969 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49792 through 49918.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (49792 + i + 1) *
      refinedSplineSample (66558 - (49792 + i) + 1)) = 209360125729406921245963780062 := by
  have hc : boundaryPieceBlock 66558 49792 127 388 129 = 209360125729406921245963780062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49918. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 735273866035001561844136096031 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49919 through 49919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (49919 + i + 1) *
      refinedSplineSample (66558 - (49919 + i) + 1)) = 1715282232583761433042419172 := by
  have hc : boundaryPieceBlock 66558 49919 1 388 128 = 1715282232583761433042419172 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49919. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 736989148267585323277178515203 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49920 through 50046.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (49920 + i + 1) *
      refinedSplineSample (66558 - (49920 + i) + 1)) = 223617524095460012059550032220 := by
  have hc : boundaryPieceBlock 66558 49920 127 389 128 = 223617524095460012059550032220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50046. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 960606672363045335336728547423 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50047 through 50047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (50047 + i + 1) *
      refinedSplineSample (66558 - (50047 + i) + 1)) = 1795943202602780336155000104 := by
  have hc : boundaryPieceBlock 66558 50047 1 389 127 = 1795943202602780336155000104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50047. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 962402615565648115672883547527 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50048 through 50174.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (50048 + i + 1) *
      refinedSplineSample (66558 - (50048 + i) + 1)) = 230066099797475442033810243977 := by
  have hc : boundaryPieceBlock 66558 50048 127 390 127 = 230066099797475442033810243977 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50174. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1192468715363123557706693791504 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50175 through 50175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (50175 + i + 1) *
      refinedSplineSample (66558 - (50175 + i) + 1)) = 1817832328485332746768061477 := by
  have hc : boundaryPieceBlock 66558 50175 1 390 126 = 1817832328485332746768061477 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50175. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1194286547691608890453461852981 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50176 through 50302.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (50176 + i + 1) *
      refinedSplineSample (66558 - (50176 + i) + 1)) = 229458623214940420162069761103 := by
  have hc : boundaryPieceBlock 66558 50176 127 391 126 = 229458623214940420162069761103 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50302. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1423745170906549310615531614084 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50303 through 50303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (50303 + i + 1) *
      refinedSplineSample (66558 - (50303 + i) + 1)) = 1787559625722093253132780338 := by
  have hc : boundaryPieceBlock 66558 50303 1 391 125 = 1787559625722093253132780338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50303. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1425532730532271403868664394422 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 49280 through 50303.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_768 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66558 - (49280 + i) + 1)) = 1425532730532271403868664394422 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
