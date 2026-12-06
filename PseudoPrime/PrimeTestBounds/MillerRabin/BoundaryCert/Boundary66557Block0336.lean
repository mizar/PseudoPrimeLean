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
/-- Verify the signed convolution on indices 21632 through 21757.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 4135014315903582579596859938469 := by
  have hc : boundaryPieceBlock 66557 21632 126 168 349 = 4135014315903582579596859938469 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21758 through 21759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (21758 + i + 1) *
      refinedSplineSample (66557 - (21758 + i) + 1)) = 71298531294267747024631688087 := by
  have hc : boundaryPieceBlock 66557 21758 2 168 348 = 71298531294267747024631688087 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21759. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 4206312847197850326621491626556 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21760 through 21885.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (21760 + i + 1) *
      refinedSplineSample (66557 - (21760 + i) + 1)) = 4865336375547408411177648304054 := by
  have hc : boundaryPieceBlock 66557 21760 126 169 348 = 4865336375547408411177648304054 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21885. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 9071649222745258737799139930610 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21886 through 21887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (21886 + i + 1) *
      refinedSplineSample (66557 - (21886 + i) + 1)) = 83292469766060875269434208776 := by
  have hc : boundaryPieceBlock 66557 21886 2 169 347 = 83292469766060875269434208776 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 21887. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 9154941692511319613068574139386 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 21888 through 22013.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (21888 + i + 1) *
      refinedSplineSample (66557 - (21888 + i) + 1)) = 5646232131377278155922809158784 := by
  have hc : boundaryPieceBlock 66557 21888 126 170 347 = 5646232131377278155922809158784 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22013. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 14801173823888597768991383298170 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22014 through 22015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (22014 + i + 1) *
      refinedSplineSample (66557 - (22014 + i) + 1)) = 96088506516195323225151725991 := by
  have hc : boundaryPieceBlock 66557 22014 2 170 346 = 96088506516195323225151725991 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22015. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 14897262330404793092216535024161 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22016 through 22141.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (22016 + i + 1) *
      refinedSplineSample (66557 - (22016 + i) + 1)) = 6477572866885252162785394789151 := by
  have hc : boundaryPieceBlock 66557 22016 126 171 346 = 6477572866885252162785394789151 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22141. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 21374835197290045255001929813312 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22142 through 22143.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (22142 + i + 1) *
      refinedSplineSample (66557 - (22142 + i) + 1)) = 109683250123879498012669252614 := by
  have hc : boundaryPieceBlock 66557 22142 2 171 345 = 109683250123879498012669252614 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22143. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 21484518447413924753014599065926 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22144 through 22269.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (22144 + i + 1) *
      refinedSplineSample (66557 - (22144 + i) + 1)) = 7358992410345572505314648472511 := by
  have hc : boundaryPieceBlock 66557 22144 126 172 345 = 7358992410345572505314648472511 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22269. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 28843510857759497258329247538437 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22270 through 22271.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (22270 + i + 1) *
      refinedSplineSample (66557 - (22270 + i) + 1)) = 124068315754382861288830094039 := by
  have hc : boundaryPieceBlock 66557 22270 2 172 344 = 124068315754382861288830094039 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22271. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 28967579173513880119618077632476 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22272 through 22397.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (22272 + i + 1) *
      refinedSplineSample (66557 - (22272 + i) + 1)) = 8289826370933508003550405734166 := by
  have hc : boundaryPieceBlock 66557 22272 126 173 344 = 8289826370933508003550405734166 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22397. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 37257405544447388123168483366642 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22398 through 22399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (22398 + i + 1) *
      refinedSplineSample (66557 - (22398 + i) + 1)) = 139231236735302940659836512061 := by
  have hc : boundaryPieceBlock 66557 22398 2 173 343 = 139231236735302940659836512061 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22399. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 37396636781182691063828319878703 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22400 through 22525.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (22400 + i + 1) *
      refinedSplineSample (66557 - (22400 + i) + 1)) = 9269217202468227171315199060569 := by
  have hc : boundaryPieceBlock 66557 22400 126 174 343 = 9269217202468227171315199060569 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22525. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 46665853983650918235143518939272 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22526 through 22527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (22526 + i + 1) *
      refinedSplineSample (66557 - (22526 + i) + 1)) = 155157353807179631158357977357 := by
  have hc : boundaryPieceBlock 66557 22526 2 174 342 = 155157353807179631158357977357 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22527. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 46821011337458097866301876916629 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22528 through 22653.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (22528 + i + 1) *
      refinedSplineSample (66557 - (22528 + i) + 1)) = 10296151712237720196164206781917 := by
  have hc : boundaryPieceBlock 66557 22528 126 175 342 = 10296151712237720196164206781917 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22653. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 57117163049695818062466083698546 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 22654 through 22655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (22654 + i + 1) *
      refinedSplineSample (66557 - (22654 + i) + 1)) = 171828985678282243561750258104 := by
  have hc : boundaryPieceBlock 66557 22654 2 175 341 = 171828985678282243561750258104 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 21632 through 22655. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 57288992035374100306027833956650 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 21632 through 22655.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_336 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (21632 + i + 1) *
      refinedSplineSample (66557 - (21632 + i) + 1)) = 57288992035374100306027833956650 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
