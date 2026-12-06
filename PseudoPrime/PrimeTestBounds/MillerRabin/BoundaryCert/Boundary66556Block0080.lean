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
/-- Verify the signed convolution on indices 5248 through 5372.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 190258843283224426028560308 := by
  have hc : boundaryPieceBlock 66556 5248 125 40 477 = 190258843283224426028560308 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5373 through 5375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (5373 + i + 1) *
      refinedSplineSample (66556 - (5373 + i) + 1)) = 4481020433367204451161346 := by
  have hc : boundaryPieceBlock 66556 5373 3 40 476 = 4481020433367204451161346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5375. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 194739863716591630479721654 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5376 through 5500.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (5376 + i + 1) *
      refinedSplineSample (66556 - (5376 + i) + 1)) = 175635918981843526308949756 := by
  have hc : boundaryPieceBlock 66556 5376 125 41 476 = 175635918981843526308949756 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5500. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 370375782698435156788671410 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5501 through 5503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (5501 + i + 1) *
      refinedSplineSample (66556 - (5501 + i) + 1)) = 3867159834609268441424922 := by
  have hc : boundaryPieceBlock 66556 5501 3 41 475 = 3867159834609268441424922 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5503. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 374242942533044425230096332 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5504 through 5628.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (5504 + i + 1) *
      refinedSplineSample (66556 - (5504 + i) + 1)) = 140568792557283681076890343 := by
  have hc : boundaryPieceBlock 66556 5504 125 42 475 = 140568792557283681076890343 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5628. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 514811735090328106306986675 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5629 through 5631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (5629 + i + 1) *
      refinedSplineSample (66556 - (5629 + i) + 1)) = 2818850020301625404245943 := by
  have hc : boundaryPieceBlock 66556 5629 3 42 474 = 2818850020301625404245943 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5631. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 517630585110629731711232618 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5632 through 5756.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (5632 + i + 1) *
      refinedSplineSample (66556 - (5632 + i) + 1)) = 90468370852947743861052442 := by
  have hc : boundaryPieceBlock 66556 5632 125 43 474 = 90468370852947743861052442 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5756. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 608098955963577475572285060 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5757 through 5759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (5757 + i + 1) *
      refinedSplineSample (66556 - (5757 + i) + 1)) = 1489049002712520697200234 := by
  have hc : boundaryPieceBlock 66556 5757 3 43 473 = 1489049002712520697200234 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5759. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 609588004966289996269485294 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5760 through 5884.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (5760 + i + 1) *
      refinedSplineSample (66556 - (5760 + i) + 1)) = 31862057627760363300366303 := by
  have hc : boundaryPieceBlock 66556 5760 125 44 473 = 31862057627760363300366303 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5884. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 641450062594050359569851597 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5885 through 5887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (5885 + i + 1) *
      refinedSplineSample (66556 - (5885 + i) + 1)) = 36502087408984153854226 := by
  have hc : boundaryPieceBlock 66556 5885 3 44 472 = 36502087408984153854226 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 5887. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 641486564681459343723705823 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 5888 through 6012.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (5888 + i + 1) *
      refinedSplineSample (66556 - (5888 + i) + 1)) = -27604577988172423083142978 := by
  have hc : boundaryPieceBlock 66556 5888 125 45 472 = -27604577988172423083142978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6012. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 613881986693286920640562845 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6013 through 6015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (6013 + i + 1) *
      refinedSplineSample (66556 - (6013 + i) + 1)) = -1334908181049759503337416 := by
  have hc : boundaryPieceBlock 66556 6013 3 45 471 = -1334908181049759503337416 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6015. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 612547078512237161137225429 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6016 through 6140.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (6016 + i + 1) *
      refinedSplineSample (66556 - (6016 + i) + 1)) = -80481474348254452189212313 := by
  have hc : boundaryPieceBlock 66556 6016 125 46 471 = -80481474348254452189212313 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6140. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 532065604163982708948013116 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6141 through 6143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (6141 + i + 1) *
      refinedSplineSample (66556 - (6141 + i) + 1)) = -2475866752988462532198250 := by
  have hc : boundaryPieceBlock 66556 6141 3 46 470 = -2475866752988462532198250 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6143. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 529589737410994246415814866 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6144 through 6268.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (6144 + i + 1) *
      refinedSplineSample (66556 - (6144 + i) + 1)) = -120424258911419380248263800 := by
  have hc : boundaryPieceBlock 66556 6144 125 47 470 = -120424258911419380248263800 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6268. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 409165478499574866167551066 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6269 through 6271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (6269 + i + 1) *
      refinedSplineSample (66556 - (6269 + i) + 1)) = -3231768688998523798573055 := by
  have hc : boundaryPieceBlock 66556 6269 3 47 469 = -3231768688998523798573055 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 5248 through 6271. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 405933709810576342368978011 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 5248 through 6271.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_80 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (5248 + i + 1) *
      refinedSplineSample (66556 - (5248 + i) + 1)) = 405933709810576342368978011 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
