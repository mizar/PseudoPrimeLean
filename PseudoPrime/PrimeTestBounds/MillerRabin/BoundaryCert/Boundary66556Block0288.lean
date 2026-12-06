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
/-- Verify the signed convolution on indices 18560 through 18684.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -884701689865671059940698217189 := by
  have hc : boundaryPieceBlock 66556 18560 125 144 373 = -884701689865671059940698217189 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18685 through 18687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (18685 + i + 1) *
      refinedSplineSample (66556 - (18685 + i) + 1)) = -22330532944031418130174008406 := by
  have hc : boundaryPieceBlock 66556 18685 3 144 372 = -22330532944031418130174008406 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18687. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -907032222809702478070872225595 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18688 through 18812.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (18688 + i + 1) *
      refinedSplineSample (66556 - (18688 + i) + 1)) = -973941765851389474494600139156 := by
  have hc : boundaryPieceBlock 66556 18688 125 145 372 = -973941765851389474494600139156 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18812. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -1880973988661091952565472364751 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18813 through 18815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (18813 + i + 1) *
      refinedSplineSample (66556 - (18813 + i) + 1)) = -24385911957292299835185805476 := by
  have hc : boundaryPieceBlock 66556 18813 3 145 371 = -24385911957292299835185805476 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18815. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -1905359900618384252400658170227 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18816 through 18940.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (18816 + i + 1) *
      refinedSplineSample (66556 - (18816 + i) + 1)) = -1055176410401395946249414166184 := by
  have hc : boundaryPieceBlock 66556 18816 125 146 371 = -1055176410401395946249414166184 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18940. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -2960536311019780198650072336411 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18941 through 18943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (18941 + i + 1) *
      refinedSplineSample (66556 - (18941 + i) + 1)) = -26219631943795089078975198339 := by
  have hc : boundaryPieceBlock 66556 18941 3 146 370 = -26219631943795089078975198339 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 18943. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -2986755942963575287729047534750 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 18944 through 19068.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (18944 + i + 1) *
      refinedSplineSample (66556 - (18944 + i) + 1)) = -1125919941805965535977442560424 := by
  have hc : boundaryPieceBlock 66556 18944 125 147 370 = -1125919941805965535977442560424 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19068. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -4112675884769540823706490095174 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19069 through 19071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (19069 + i + 1) *
      refinedSplineSample (66556 - (19069 + i) + 1)) = -27771153137682013564215304891 := by
  have hc : boundaryPieceBlock 66556 19069 3 147 369 = -27771153137682013564215304891 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19071. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -4140447037907222837270705400065 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19072 through 19196.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (19072 + i + 1) *
      refinedSplineSample (66556 - (19072 + i) + 1)) = -1183618048141110192598118666926 := by
  have hc : boundaryPieceBlock 66556 19072 125 148 369 = -1183618048141110192598118666926 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19196. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -5324065086048333029868824066991 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19197 through 19199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (19197 + i + 1) *
      refinedSplineSample (66556 - (19197 + i) + 1)) = -28978508148403264423933599884 := by
  have hc : boundaryPieceBlock 66556 19197 3 148 368 = -28978508148403264423933599884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19199. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -5353043594196736294292757666875 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19200 through 19324.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (19200 + i + 1) *
      refinedSplineSample (66556 - (19200 + i) + 1)) = -1225671404356943910548460815253 := by
  have hc : boundaryPieceBlock 66556 19200 125 149 368 = -1225671404356943910548460815253 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19324. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -6578714998553680204841218482128 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19325 through 19327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (19325 + i + 1) *
      refinedSplineSample (66556 - (19325 + i) + 1)) = -29779009528130396046686643911 := by
  have hc : boundaryPieceBlock 66556 19325 3 149 367 = -29779009528130396046686643911 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19327. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -6608494008081810600887905126039 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19328 through 19452.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (19328 + i + 1) *
      refinedSplineSample (66556 - (19328 + i) + 1)) = -1249464264088866322510375337379 := by
  have hc : boundaryPieceBlock 66556 19328 125 150 367 = -1249464264088866322510375337379 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19452. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -7857958272170676923398280463418 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19453 through 19455.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (19453 + i + 1) *
      refinedSplineSample (66556 - (19453 + i) + 1)) = -30109853184022940727271813334 := by
  have hc : boundaryPieceBlock 66556 19453 3 150 366 = -30109853184022940727271813334 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19455. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -7888068125354699864125552276752 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19456 through 19580.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (19456 + i + 1) *
      refinedSplineSample (66556 - (19456 + i) + 1)) = -1252379087957336390886174386711 := by
  have hc : boundaryPieceBlock 66556 19456 125 151 366 = -1252379087957336390886174386711 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19580. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -9140447213312036255011726663463 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 19581 through 19583.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (19581 + i + 1) *
      refinedSplineSample (66556 - (19581 + i) + 1)) = -29908251717606286138363672821 := by
  have hc : boundaryPieceBlock 66556 19581 3 151 365 = -29908251717606286138363672821 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 18560 through 19583. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -9170355465029642541150090336284 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 18560 through 19583.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_288 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (18560 + i + 1) *
      refinedSplineSample (66556 - (18560 + i) + 1)) = -9170355465029642541150090336284 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
