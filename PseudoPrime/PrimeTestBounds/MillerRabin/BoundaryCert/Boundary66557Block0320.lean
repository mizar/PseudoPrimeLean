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
/-- Verify the signed convolution on indices 20608 through 20733.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 74993854797235096772274582675 := by
  have hc : boundaryPieceBlock 66557 20608 126 160 357 = 74993854797235096772274582675 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20734 through 20735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (20734 + i + 1) *
      refinedSplineSample (66557 - (20734 + i) + 1)) = 3781771813761958819587410621 := by
  have hc : boundaryPieceBlock 66557 20734 2 160 356 = 3781771813761958819587410621 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20735. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 78775626610997055591861993296 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20736 through 20861.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (20736 + i + 1) *
      refinedSplineSample (66557 - (20736 + i) + 1)) = 416276843828521959432787662596 := by
  have hc : boundaryPieceBlock 66557 20736 126 161 356 = 416276843828521959432787662596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20861. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 495052470439519015024649655892 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20862 through 20863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (20862 + i + 1) *
      refinedSplineSample (66557 - (20862 + i) + 1)) = 9555091208003656731471348768 := by
  have hc : boundaryPieceBlock 66557 20862 2 161 355 = 9555091208003656731471348768 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20863. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 504607561647522671756121004660 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20864 through 20989.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (20864 + i + 1) *
      refinedSplineSample (66557 - (20864 + i) + 1)) = 802881353217245677272921380862 := by
  have hc : boundaryPieceBlock 66557 20864 126 162 355 = 802881353217245677272921380862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20989. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 1307488914864768349029042385522 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20990 through 20991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (20990 + i + 1) *
      refinedSplineSample (66557 - (20990 + i) + 1)) = 16058376111276134009852306592 := by
  have hc : boundaryPieceBlock 66557 20990 2 162 354 = 16058376111276134009852306592 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 20991. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 1323547290976044483038894692114 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 20992 through 21117.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (20992 + i + 1) *
      refinedSplineSample (66557 - (20992 + i) + 1)) = 1236082175508988220370323508507 := by
  have hc : boundaryPieceBlock 66557 20992 126 163 354 = 1236082175508988220370323508507 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21117. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 2559629466485032703409218200621 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21118 through 21119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (21118 + i + 1) *
      refinedSplineSample (66557 - (21118 + i) + 1)) = 23310566514203076570936524700 := by
  have hc : boundaryPieceBlock 66557 21118 2 163 353 = 23310566514203076570936524700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21119. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 2582940032999235779980154725321 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21120 through 21245.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (21120 + i + 1) *
      refinedSplineSample (66557 - (21120 + i) + 1)) = 1717020088548478087202599992279 := by
  have hc : boundaryPieceBlock 66557 21120 126 164 353 = 1717020088548478087202599992279 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21245. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 4299960121547713867182754717600 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21246 through 21247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (21246 + i + 1) *
      refinedSplineSample (66557 - (21246 + i) + 1)) = 31328969355816366567973305327 := by
  have hc : boundaryPieceBlock 66557 21246 2 164 352 = 31328969355816366567973305327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21247. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 4331289090903530233750728022927 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21248 through 21373.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (21248 + i + 1) *
      refinedSplineSample (66557 - (21248 + i) + 1)) = 2246714925705537874137670783085 := by
  have hc : boundaryPieceBlock 66557 21248 126 165 352 = 2246714925705537874137670783085 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21373. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 6578004016609068107888398806012 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21374 through 21375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (21374 + i + 1) *
      refinedSplineSample (66557 - (21374 + i) + 1)) = 40128402160941808828389172496 := by
  have hc : boundaryPieceBlock 66557 21374 2 165 351 = 40128402160941808828389172496 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21375. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 6618132418770009916716787978508 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21376 through 21501.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (21376 + i + 1) *
      refinedSplineSample (66557 - (21376 + i) + 1)) = 2825958328502799673417414435974 := by
  have hc : boundaryPieceBlock 66557 21376 126 166 351 = 2825958328502799673417414435974 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21501. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 9444090747272809590134202414482 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21502 through 21503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (21502 + i + 1) *
      refinedSplineSample (66557 - (21502 + i) + 1)) = 49719078716433729287421198516 := by
  have hc : boundaryPieceBlock 66557 21502 2 166 350 = 49719078716433729287421198516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21503. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 9493809825989243319421623612998 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21504 through 21629.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (21504 + i + 1) *
      refinedSplineSample (66557 - (21504 + i) + 1)) = 3455275507168746103486240207767 := by
  have hc : boundaryPieceBlock 66557 21504 126 167 350 = 3455275507168746103486240207767 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21629. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 12949085333157989422907863820765 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21630 through 21631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (21630 + i + 1) *
      refinedSplineSample (66557 - (21630 + i) + 1)) = 60107660270986525396307190160 := by
  have hc : boundaryPieceBlock 66557 21630 2 167 349 = 60107660270986525396307190160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 20608 through 21631. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 13009192993428975948304171010925 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 20608 through 21631.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_320 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (20608 + i + 1) *
      refinedSplineSample (66557 - (20608 + i) + 1)) = 13009192993428975948304171010925 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
