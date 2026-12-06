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
/-- Verify the signed convolution on indices 60544 through 60668.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = -27604577988172423083142978 := by
  have hc : boundaryPieceBlock 66556 60544 125 472 45 = -27604577988172423083142978 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60669 through 60671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (60669 + i + 1) *
      refinedSplineSample (66556 - (60669 + i) + 1)) = 36502087408984153854226 := by
  have hc : boundaryPieceBlock 66556 60669 3 472 44 = 36502087408984153854226 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60671. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = -27568075900763438929288752 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60672 through 60796.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (60672 + i + 1) *
      refinedSplineSample (66556 - (60672 + i) + 1)) = 31862057627760363300366303 := by
  have hc : boundaryPieceBlock 66556 60672 125 473 44 = 31862057627760363300366303 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60796. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 4293981726996924371077551 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60797 through 60799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (60797 + i + 1) *
      refinedSplineSample (66556 - (60797 + i) + 1)) = 1489049002712520697200234 := by
  have hc : boundaryPieceBlock 66556 60797 3 473 43 = 1489049002712520697200234 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60799. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 5783030729709445068277785 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60800 through 60924.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (60800 + i + 1) *
      refinedSplineSample (66556 - (60800 + i) + 1)) = 90468370852947743861052442 := by
  have hc : boundaryPieceBlock 66556 60800 125 474 43 = 90468370852947743861052442 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60924. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 96251401582657188929330227 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60925 through 60927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (60925 + i + 1) *
      refinedSplineSample (66556 - (60925 + i) + 1)) = 2818850020301625404245943 := by
  have hc : boundaryPieceBlock 66556 60925 3 474 42 = 2818850020301625404245943 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 60927. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 99070251602958814333576170 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 60928 through 61052.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (60928 + i + 1) *
      refinedSplineSample (66556 - (60928 + i) + 1)) = 140568792557283681076890343 := by
  have hc : boundaryPieceBlock 66556 60928 125 475 42 = 140568792557283681076890343 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61052. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 239639044160242495410466513 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61053 through 61055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (61053 + i + 1) *
      refinedSplineSample (66556 - (61053 + i) + 1)) = 3867159834609268441424922 := by
  have hc : boundaryPieceBlock 66556 61053 3 475 41 = 3867159834609268441424922 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61055. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 243506203994851763851891435 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61056 through 61180.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (61056 + i + 1) *
      refinedSplineSample (66556 - (61056 + i) + 1)) = 175635918981843526308949756 := by
  have hc : boundaryPieceBlock 66556 61056 125 476 41 = 175635918981843526308949756 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61180. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 419142122976695290160841191 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61181 through 61183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (61181 + i + 1) *
      refinedSplineSample (66556 - (61181 + i) + 1)) = 4481020433367204451161346 := by
  have hc : boundaryPieceBlock 66556 61181 3 476 40 = 4481020433367204451161346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61183. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 423623143410062494612002537 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61184 through 61308.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (61184 + i + 1) *
      refinedSplineSample (66556 - (61184 + i) + 1)) = 190258843283224426028560308 := by
  have hc : boundaryPieceBlock 66556 61184 125 477 40 = 190258843283224426028560308 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61308. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 613881986693286920640562845 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61309 through 61311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (61309 + i + 1) *
      refinedSplineSample (66556 - (61309 + i) + 1)) = 4569862382672317483969202 := by
  have hc : boundaryPieceBlock 66556 61309 3 477 39 = 4569862382672317483969202 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61311. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 618451849075959238124532047 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61312 through 61436.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (61312 + i + 1) *
      refinedSplineSample (66556 - (61312 + i) + 1)) = 184671342240627109075799369 := by
  have hc : boundaryPieceBlock 66556 61312 125 478 39 = 184671342240627109075799369 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61436. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 803123191316586347200331416 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61437 through 61439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (61437 + i + 1) *
      refinedSplineSample (66556 - (61437 + i) + 1)) = 4225024464136819565576142 := by
  have hc : boundaryPieceBlock 66556 61437 3 478 38 = 4225024464136819565576142 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61439. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 807348215780723166765907558 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61440 through 61564.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (61440 + i + 1) *
      refinedSplineSample (66556 - (61440 + i) + 1)) = 162116662608095679648492745 := by
  have hc : boundaryPieceBlock 66556 61440 125 479 38 = 162116662608095679648492745 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61564. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 969464878388818846414400303 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 61565 through 61567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (61565 + i + 1) *
      refinedSplineSample (66556 - (61565 + i) + 1)) = 3502586360076943878384025 := by
  have hc : boundaryPieceBlock 66556 61565 3 479 37 = 3502586360076943878384025 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 60544 through 61567. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 972967464748895790292784328 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 60544 through 61567.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_944 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (60544 + i + 1) *
      refinedSplineSample (66556 - (60544 + i) + 1)) = 972967464748895790292784328 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
