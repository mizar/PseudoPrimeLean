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
/-- Verify the signed convolution on indices 49280 through 49407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 65147985907278859019357429448 := by
  have hc : boundaryPieceBlock 66559 49280 128 384 133 = 65147985907278859019357429448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49408 through 49535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (49408 + i + 1) *
      refinedSplineSample (66559 - (49408 + i) + 1)) = 115258161864420570750398361525 := by
  have hc : boundaryPieceBlock 66559 49408 128 385 132 = 115258161864420570750398361525 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49535. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 180406147771699429769755790973 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49536 through 49663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (49536 + i + 1) *
      refinedSplineSample (66559 - (49536 + i) + 1)) = 156186140423683268894967422878 := by
  have hc : boundaryPieceBlock 66559 49536 128 386 131 = 156186140423683268894967422878 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49663. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 336592288195382698664723213851 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49664 through 49791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (49664 + i + 1) *
      refinedSplineSample (66559 - (49664 + i) + 1)) = 188016586296240540758622789490 := by
  have hc : boundaryPieceBlock 66559 49664 128 387 130 = 188016586296240540758622789490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49791. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 524608874491623239423346003341 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49792 through 49919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (49792 + i + 1) *
      refinedSplineSample (66559 - (49792 + i) + 1)) = 210920498176710192820617713617 := by
  have hc : boundaryPieceBlock 66559 49792 128 388 129 = 210920498176710192820617713617 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 49919. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 735529372668333432243963716958 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 49920 through 50047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (49920 + i + 1) *
      refinedSplineSample (66559 - (49920 + i) + 1)) = 225321889843567431102820242361 := by
  have hc : boundaryPieceBlock 66559 49920 128 389 128 = 225321889843567431102820242361 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50047. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 960851262511900863346783959319 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50048 through 50175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (50048 + i + 1) *
      refinedSplineSample (66559 - (50048 + i) + 1)) = 231850813841736425795405629512 := by
  have hc : boundaryPieceBlock 66559 50048 128 390 127 = 231850813841736425795405629512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50175. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 1192702076353637289142189588831 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50176 through 50303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (50176 + i + 1) *
      refinedSplineSample (66559 - (50176 + i) + 1)) = 231265255605435822229643336244 := by
  have hc : boundaryPieceBlock 66559 50176 128 391 126 = 231265255605435822229643336244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50303. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 1423967331959073111371832925075 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50304 through 50431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66559 - (50304 + i) + 1)) = 224470266630199836223943992485 := by
  have hc : boundaryPieceBlock 66559 50304 128 392 125 = 224470266630199836223943992485 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50431. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 1648437598589272947595776917560 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50432 through 50559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (50432 + i + 1) *
      refinedSplineSample (66559 - (50432 + i) + 1)) = 212454706455689214376607758235 := by
  have hc : boundaryPieceBlock 66559 50432 128 393 124 = 212454706455689214376607758235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50559. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 1860892305044962161972384675795 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50560 through 50687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (50560 + i + 1) *
      refinedSplineSample (66559 - (50560 + i) + 1)) = 196246332803336402685324282864 := by
  have hc : boundaryPieceBlock 66559 50560 128 394 123 = 196246332803336402685324282864 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50687. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2057138637848298564657708958659 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50688 through 50815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (50688 + i + 1) *
      refinedSplineSample (66559 - (50688 + i) + 1)) = 176893458700707552191452012429 := by
  have hc : boundaryPieceBlock 66559 50688 128 395 122 = 176893458700707552191452012429 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50815. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2234032096549006116849160971088 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50816 through 50943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (50816 + i + 1) *
      refinedSplineSample (66559 - (50816 + i) + 1)) = 155437312864778958692928993514 := by
  have hc : boundaryPieceBlock 66559 50816 128 396 121 = 155437312864778958692928993514 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 50943. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2389469409413785075542089964602 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50944 through 51071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (50944 + i + 1) *
      refinedSplineSample (66559 - (50944 + i) + 1)) = 132872674870980290018401358281 := by
  have hc : boundaryPieceBlock 66559 50944 128 397 120 = 132872674870980290018401358281 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 51071. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2522342084284765365560491322883 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51072 through 51199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (51072 + i + 1) *
      refinedSplineSample (66559 - (51072 + i) + 1)) = 110119257228381221407659763904 := by
  have hc : boundaryPieceBlock 66559 51072 128 398 119 = 110119257228381221407659763904 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 51199. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2632461341513146586968151086787 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51200 through 51327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (51200 + i + 1) *
      refinedSplineSample (66559 - (51200 + i) + 1)) = 87997579345780599418080967142 := by
  have hc : boundaryPieceBlock 66559 51200 128 399 118 = 87997579345780599418080967142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 49280 through 51327. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2720458920858927186386232053929 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 49280 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_384 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (49280 + i + 1) *
      refinedSplineSample (66559 - (49280 + i) + 1)) = 2720458920858927186386232053929 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
