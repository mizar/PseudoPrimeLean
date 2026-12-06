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
/-- Verify the signed convolution on indices 16512 through 16638.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 223617524095460012059550032220 := by
  have hc : boundaryPieceBlock 66558 16512 127 128 389 = 223617524095460012059550032220 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16639 through 16639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (16639 + i + 1) *
      refinedSplineSample (66558 - (16639 + i) + 1)) = 1715282232583761433042419172 := by
  have hc : boundaryPieceBlock 66558 16639 1 128 388 = 1715282232583761433042419172 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16639. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 225332806328043773492592451392 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16640 through 16766.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (16640 + i + 1) *
      refinedSplineSample (66558 - (16640 + i) + 1)) = 209360125729406921245963780062 := by
  have hc : boundaryPieceBlock 66558 16640 127 129 388 = 209360125729406921245963780062 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16766. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 434692932057450694738556231454 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16767 through 16767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (16767 + i + 1) *
      refinedSplineSample (66558 - (16767 + i) + 1)) = 1570597219289770856072802630 := by
  have hc : boundaryPieceBlock 66558 16767 1 129 387 = 1570597219289770856072802630 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16767. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 436263529276740465594629034084 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16768 through 16894.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (16768 + i + 1) *
      refinedSplineSample (66558 - (16768 + i) + 1)) = 186668334379227350621319863134 := by
  have hc : boundaryPieceBlock 66558 16768 127 130 387 = 186668334379227350621319863134 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16894. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 622931863655967816215948897218 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16895 through 16895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (16895 + i + 1) *
      refinedSplineSample (66558 - (16895 + i) + 1)) = 1357374247398129417910277202 := by
  have hc : boundaryPieceBlock 66558 16895 1 130 386 = 1357374247398129417910277202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 16895. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 624289237903365945633859174420 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 16896 through 17022.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (16896 + i + 1) *
      refinedSplineSample (66558 - (16896 + i) + 1)) = 155120191110890867680582705847 := by
  have hc : boundaryPieceBlock 66558 16896 127 131 386 = 155120191110890867680582705847 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17022. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 779409429014256813314441880267 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17023 through 17023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (17023 + i + 1) *
      refinedSplineSample (66558 - (17023 + i) + 1)) = 1073535893466240366130326982 := by
  have hc : boundaryPieceBlock 66558 17023 1 131 385 = 1073535893466240366130326982 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17023. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 780482964907723053680572207249 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17024 through 17150.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (17024 + i + 1) *
      refinedSplineSample (66558 - (17024 + i) + 1)) = 114545468358553404878880085673 := by
  have hc : boundaryPieceBlock 66558 17024 127 132 385 = 114545468358553404878880085673 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17150. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 895028433266276458559452292922 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17151 through 17151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (17151 + i + 1) *
      refinedSplineSample (66558 - (17151 + i) + 1)) = 718299855820922755230636065 := by
  have hc : boundaryPieceBlock 66558 17151 1 132 384 = 718299855820922755230636065 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17151. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 895746733122097381314682928987 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17152 through 17278.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (17152 + i + 1) *
      refinedSplineSample (66558 - (17152 + i) + 1)) = 64859939240947954022045618436 := by
  have hc : boundaryPieceBlock 66558 17152 127 133 384 = 64859939240947954022045618436 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17278. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 960606672363045335336728547423 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17279 through 17279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (17279 + i + 1) *
      refinedSplineSample (66558 - (17279 + i) + 1)) = 291220663812554013463617055 := by
  have hc : boundaryPieceBlock 66558 17279 1 133 383 = 291220663812554013463617055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17279. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 960897893026857889350192164478 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17280 through 17406.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (17280 + i + 1) *
      refinedSplineSample (66558 - (17280 + i) + 1)) = 6161268950221001414810413447 := by
  have hc : boundaryPieceBlock 66558 17280 127 134 383 = 6161268950221001414810413447 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17406. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 967059161977078890765002577925 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17407 through 17407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (17407 + i + 1) *
      refinedSplineSample (66558 - (17407 + i) + 1)) = -205614155922371514820422270 := by
  have hc : boundaryPieceBlock 66558 17407 1 134 382 = -205614155922371514820422270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17407. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 966853547821156519250182155655 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17408 through 17534.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (17408 + i + 1) *
      refinedSplineSample (66558 - (17408 + i) + 1)) = -61185661224601371678805629189 := by
  have hc : boundaryPieceBlock 66558 17408 127 135 382 = -61185661224601371678805629189 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17534. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 905667886596555147571376526466 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 17535 through 17535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (17535 + i + 1) *
      refinedSplineSample (66558 - (17535 + i) + 1)) = -768641385383264778266135615 := by
  have hc : boundaryPieceBlock 66558 17535 1 135 381 = -768641385383264778266135615 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 16512 through 17535. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 904899245211171882793110390851 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 16512 through 17535.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_256 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (16512 + i + 1) *
      refinedSplineSample (66558 - (16512 + i) + 1)) = 904899245211171882793110390851 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
