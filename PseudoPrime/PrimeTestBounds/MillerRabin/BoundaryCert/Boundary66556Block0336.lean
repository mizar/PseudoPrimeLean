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

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21632 through 21756.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 4099615397685801216169867306231 := by
  have hc : boundaryPieceBlock 66556 21632 125 168 349 = 4099615397685801216169867306231 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21757 through 21759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (21757 + i + 1) *
      refinedSplineSample (66556 - (21757 + i) + 1)) = 106884618411601953309436058515 := by
  have hc : boundaryPieceBlock 66556 21757 3 168 348 = 106884618411601953309436058515 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21759. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 4206500016097403169479303364746 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21760 through 21884.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (21760 + i + 1) *
      refinedSplineSample (66556 - (21760 + i) + 1)) = 4823974037621808131807573530674 := by
  have hc : boundaryPieceBlock 66556 21760 125 169 348 = 4823974037621808131807573530674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21884. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 9030474053719211301286876895420 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21885 through 21887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (21885 + i + 1) *
      refinedSplineSample (66556 - (21885 + i) + 1)) = 124871526046123282763836302305 := by
  have hc : boundaryPieceBlock 66556 21885 3 169 347 = 124871526046123282763836302305 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21887. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 9155345579765334584050713197725 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21888 through 22012.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (21888 + i + 1) *
      refinedSplineSample (66556 - (21888 + i) + 1)) = 5598506251564499564656862464253 := by
  have hc : boundaryPieceBlock 66556 21888 125 170 347 = 5598506251564499564656862464253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22012. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 14753851831329834148707575661978 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22013 through 22015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (22013 + i + 1) *
      refinedSplineSample (66556 - (22013 + i) + 1)) = 144061613338696164762803385542 := by
  have hc : boundaryPieceBlock 66556 22013 3 170 346 = 144061613338696164762803385542 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22015. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 14897913444668530313470379047520 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22016 through 22140.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (22016 + i + 1) *
      refinedSplineSample (66556 - (22016 + i) + 1)) = 6423084803912803120855429148921 := by
  have hc : boundaryPieceBlock 66556 22016 125 171 346 = 6423084803912803120855429148921 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22140. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 21320998248581333434325808196441 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22141 through 22143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (22141 + i + 1) *
      refinedSplineSample (66556 - (22141 + i) + 1)) = 164449808214844700060075230837 := by
  have hc : boundaryPieceBlock 66556 22141 3 171 345 = 164449808214844700060075230837 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22143. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 21485448056796178134385883427278 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22144 through 22268.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (22144 + i + 1) *
      refinedSplineSample (66556 - (22144 + i) + 1)) = 7297347483827723315938326225572 := by
  have hc : boundaryPieceBlock 66556 22144 125 172 345 = 7297347483827723315938326225572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22268. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 28782795540623901450324209652850 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22269 through 22271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (22269 + i + 1) *
      refinedSplineSample (66556 - (22269 + i) + 1)) = 186023558363301992821090607396 := by
  have hc : boundaryPieceBlock 66556 22269 3 172 344 = 186023558363301992821090607396 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22271. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 28968819098987203443145300260246 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22272 through 22396.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (22272 + i + 1) *
      refinedSplineSample (66556 - (22272 + i) + 1)) = 8220635885030819161928681275993 := by
  have hc : boundaryPieceBlock 66556 22272 125 173 344 = 8220635885030819161928681275993 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22396. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 37189454984018022605073981536239 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22397 through 22399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (22397 + i + 1) *
      refinedSplineSample (66556 - (22397 + i) + 1)) = 208764177539026474880668073711 := by
  have hc : boundaryPieceBlock 66556 22397 3 173 343 = 208764177539026474880668073711 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22399. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 37398219161557049079954649609950 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22400 through 22524.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (22400 + i + 1) *
      refinedSplineSample (66556 - (22400 + i) + 1)) = 9192099543906185563026262969623 := by
  have hc : boundaryPieceBlock 66556 22400 125 174 343 = 9192099543906185563026262969623 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22524. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 46590318705463234642980912579573 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22525 through 22527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (22525 + i + 1) *
      refinedSplineSample (66556 - (22525 + i) + 1)) = 232649683702653742051198681367 := by
  have hc : boundaryPieceBlock 66556 22525 3 174 342 = 232649683702653742051198681367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22527. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 46822968389165888385032111260940 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22528 through 22652.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (22528 + i + 1) *
      refinedSplineSample (66556 - (22528 + i) + 1)) = 10210733848190918192176886299045 := by
  have hc : boundaryPieceBlock 66556 22528 125 175 342 = 10210733848190918192176886299045 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22652. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 57033702237356806577208997559985 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22653 through 22655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (22653 + i + 1) *
      refinedSplineSample (66556 - (22653 + i) + 1)) = 257653569926124049947173925036 := by
  have hc : boundaryPieceBlock 66556 22653 3 175 341 = 257653569926124049947173925036 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22655. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 57291355807282930627156171485021 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66556 - (21632 + i) + 1)) = 57291355807282930627156171485021 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
