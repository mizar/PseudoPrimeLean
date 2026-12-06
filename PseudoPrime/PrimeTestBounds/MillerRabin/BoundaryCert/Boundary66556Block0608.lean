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
/-- Verify the signed convolution on indices 39040 through 39164.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 62033840107743524913314652492639 := by
  have hc : boundaryPieceBlock 66556 39040 125 304 213 = 62033840107743524913314652492639 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39165 through 39167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (39165 + i + 1) *
      refinedSplineSample (66556 - (39165 + i) + 1)) = 1474132083929388789860272722847 := by
  have hc : boundaryPieceBlock 66556 39165 3 304 212 = 1474132083929388789860272722847 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39167. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 63507972191672913703174925215486 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39168 through 39292.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (39168 + i + 1) *
      refinedSplineSample (66556 - (39168 + i) + 1)) = 60804185880594491678047057615484 := by
  have hc : boundaryPieceBlock 66556 39168 125 305 212 = 60804185880594491678047057615484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39292. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 124312158072267405381221982830970 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39293 through 39295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (39293 + i + 1) *
      refinedSplineSample (66556 - (39293 + i) + 1)) = 1444390678222169911630894297708 := by
  have hc : boundaryPieceBlock 66556 39293 3 305 211 = 1444390678222169911630894297708 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39295. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 125756548750489575292852877128678 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39296 through 39420.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (39296 + i + 1) *
      refinedSplineSample (66556 - (39296 + i) + 1)) = 59555440684717163058991048272773 := by
  have hc : boundaryPieceBlock 66556 39296 125 306 211 = 59555440684717163058991048272773 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39420. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 185311989435206738351843925401451 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39421 through 39423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (39421 + i + 1) *
      refinedSplineSample (66556 - (39421 + i) + 1)) = 1414192862937150254074042035360 := by
  have hc : boundaryPieceBlock 66556 39421 3 306 210 = 1414192862937150254074042035360 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39423. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 186726182298143888605917967436811 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39424 through 39548.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (39424 + i + 1) *
      refinedSplineSample (66556 - (39424 + i) + 1)) = 58287738850980744270435894774258 := by
  have hc : boundaryPieceBlock 66556 39424 125 307 210 = 58287738850980744270435894774258 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39548. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 245013921149124632876353862211069 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39549 through 39551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (39549 + i + 1) *
      refinedSplineSample (66556 - (39549 + i) + 1)) = 1383541555121649452823223940264 := by
  have hc : boundaryPieceBlock 66556 39549 3 307 209 = 1383541555121649452823223940264 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39551. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 246397462704246282329177086151333 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39552 through 39676.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (39552 + i + 1) *
      refinedSplineSample (66556 - (39552 + i) + 1)) = 57001213866270554476285369217321 := by
  have hc : boundaryPieceBlock 66556 39552 125 308 209 = 57001213866270554476285369217321 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39676. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 303398676570516836805462455368654 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39677 through 39679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (39677 + i + 1) *
      refinedSplineSample (66556 - (39677 + i) + 1)) = 1352440505683483394546302607177 := by
  have hc : boundaryPieceBlock 66556 39677 3 308 208 = 1352440505683483394546302607177 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39679. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 304751117076200320200008757975831 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39680 through 39804.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (39680 + i + 1) *
      refinedSplineSample (66556 - (39680 + i) + 1)) = 55696069279458437492755443860019 := by
  have hc : boundaryPieceBlock 66556 39680 125 309 208 = 55696069279458437492755443860019 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39804. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 360447186355658757692764201835850 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39805 through 39807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (39805 + i + 1) *
      refinedSplineSample (66556 - (39805 + i) + 1)) = 1320895828522885831229258512890 := by
  have hc : boundaryPieceBlock 66556 39805 3 309 207 = 1320895828522885831229258512890 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39807. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 361768082184181643523993460348740 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39808 through 39932.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (39808 + i + 1) *
      refinedSplineSample (66556 - (39808 + i) + 1)) = 54372606016680881773675018151148 := by
  have hc : boundaryPieceBlock 66556 39808 125 310 207 = 54372606016680881773675018151148 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39932. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 416140688200862525297668478499888 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39933 through 39935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (39933 + i + 1) *
      refinedSplineSample (66556 - (39933 + i) + 1)) = 1288915554662765949431211974700 := by
  have hc : boundaryPieceBlock 66556 39933 3 310 206 = 1288915554662765949431211974700 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39935. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 417429603755525291247099690474588 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39936 through 40060.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (39936 + i + 1) *
      refinedSplineSample (66556 - (39936 + i) + 1)) = 53031138533744683551938004297584 := by
  have hc : boundaryPieceBlock 66556 39936 125 311 206 = 53031138533744683551938004297584 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40060. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 470460742289269974799037694772172 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40061 through 40063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (40061 + i + 1) *
      refinedSplineSample (66556 - (40061 + i) + 1)) = 1256506842891860847266850130150 := by
  have hc : boundaryPieceBlock 66556 40061 3 311 205 = 1256506842891860847266850130150 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40063. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 471717249132161835646304544902322 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66556 - (39040 + i) + 1)) = 471717249132161835646304544902322 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
