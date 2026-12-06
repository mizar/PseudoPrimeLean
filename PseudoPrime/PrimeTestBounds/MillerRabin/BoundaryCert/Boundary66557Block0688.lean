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
/-- Verify the signed convolution on indices 44160 through 44285.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 8289826370933508003550405734166 := by
  have hc : boundaryPieceBlock 66557 44160 126 344 173 = 8289826370933508003550405734166 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44286 through 44287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (44286 + i + 1) *
      refinedSplineSample (66557 - (44286 + i) + 1)) = 124068315754382861288830094039 := by
  have hc : boundaryPieceBlock 66557 44286 2 344 172 = 124068315754382861288830094039 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44287. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 8413894686687890864839235828205 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44288 through 44413.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (44288 + i + 1) *
      refinedSplineSample (66557 - (44288 + i) + 1)) = 7358992410345572505314648472511 := by
  have hc : boundaryPieceBlock 66557 44288 126 345 172 = 7358992410345572505314648472511 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44413. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 15772887097033463370153884300716 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44414 through 44415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (44414 + i + 1) *
      refinedSplineSample (66557 - (44414 + i) + 1)) = 109683250123879498012669252614 := by
  have hc : boundaryPieceBlock 66557 44414 2 345 171 = 109683250123879498012669252614 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44415. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 15882570347157342868166553553330 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44416 through 44541.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (44416 + i + 1) *
      refinedSplineSample (66557 - (44416 + i) + 1)) = 6477572866885252162785394789151 := by
  have hc : boundaryPieceBlock 66557 44416 126 346 171 = 6477572866885252162785394789151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44541. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 22360143214042595030951948342481 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44542 through 44543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (44542 + i + 1) *
      refinedSplineSample (66557 - (44542 + i) + 1)) = 96088506516195323225151725991 := by
  have hc : boundaryPieceBlock 66557 44542 2 346 170 = 96088506516195323225151725991 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44543. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 22456231720558790354177100068472 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44544 through 44669.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (44544 + i + 1) *
      refinedSplineSample (66557 - (44544 + i) + 1)) = 5646232131377278155922809158784 := by
  have hc : boundaryPieceBlock 66557 44544 126 347 170 = 5646232131377278155922809158784 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44669. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 28102463851936068510099909227256 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44670 through 44671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (44670 + i + 1) *
      refinedSplineSample (66557 - (44670 + i) + 1)) = 83292469766060875269434208776 := by
  have hc : boundaryPieceBlock 66557 44670 2 347 169 = 83292469766060875269434208776 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44671. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 28185756321702129385369343436032 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44672 through 44797.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (44672 + i + 1) *
      refinedSplineSample (66557 - (44672 + i) + 1)) = 4865336375547408411177648304054 := by
  have hc : boundaryPieceBlock 66557 44672 126 348 169 = 4865336375547408411177648304054 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44797. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 33051092697249537796546991740086 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44798 through 44799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (44798 + i + 1) *
      refinedSplineSample (66557 - (44798 + i) + 1)) = 71298531294267747024631688087 := by
  have hc : boundaryPieceBlock 66557 44798 2 348 168 = 71298531294267747024631688087 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44799. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 33122391228543805543571623428173 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44800 through 44925.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (44800 + i + 1) *
      refinedSplineSample (66557 - (44800 + i) + 1)) = 4135014315903582579596859938469 := by
  have hc : boundaryPieceBlock 66557 44800 126 349 168 = 4135014315903582579596859938469 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44925. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 37257405544447388123168483366642 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44926 through 44927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (44926 + i + 1) *
      refinedSplineSample (66557 - (44926 + i) + 1)) = 60107660270986525396307190160 := by
  have hc : boundaryPieceBlock 66557 44926 2 349 167 = 60107660270986525396307190160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44927. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 37317513204718374648564790556802 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44928 through 45053.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (44928 + i + 1) *
      refinedSplineSample (66557 - (44928 + i) + 1)) = 3455275507168746103486240207767 := by
  have hc : boundaryPieceBlock 66557 44928 126 350 167 = 3455275507168746103486240207767 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45053. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 40772788711887120752051030764569 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45054 through 45055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (45054 + i + 1) *
      refinedSplineSample (66557 - (45054 + i) + 1)) = 49719078716433729287421198516 := by
  have hc : boundaryPieceBlock 66557 45054 2 350 166 = 49719078716433729287421198516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45055. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 40822507790603554481338451963085 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45056 through 45181.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (45056 + i + 1) *
      refinedSplineSample (66557 - (45056 + i) + 1)) = 2825958328502799673417414435974 := by
  have hc : boundaryPieceBlock 66557 45056 126 351 166 = 2825958328502799673417414435974 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45181. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 43648466119106354154755866399059 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45182 through 45183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (45182 + i + 1) *
      refinedSplineSample (66557 - (45182 + i) + 1)) = 40128402160941808828389172496 := by
  have hc : boundaryPieceBlock 66557 45182 2 351 165 = 40128402160941808828389172496 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45183. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 43688594521267295963584255571555 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66557 - (44160 + i) + 1)) = 43688594521267295963584255571555 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
