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
/-- Verify the signed convolution on indices 36992 through 37116.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 78956534933871968062436807124322 := by
  have hc : boundaryPieceBlock 66556 36992 125 288 229 = 78956534933871968062436807124322 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37117 through 37119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (37117 + i + 1) *
      refinedSplineSample (66556 - (37117 + i) + 1)) = 1884322457444355867464507599089 := by
  have hc : boundaryPieceBlock 66556 37117 3 288 228 = 1884322457444355867464507599089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37119. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 80840857391316323929901314723411 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37120 through 37244.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (37120 + i + 1) *
      refinedSplineSample (66556 - (37120 + i) + 1)) = 78062429248718548192061161562532 := by
  have hc : boundaryPieceBlock 66556 37120 125 289 228 = 78062429248718548192061161562532 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37244. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 158903286640034872121962476285943 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37245 through 37247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (37245 + i + 1) *
      refinedSplineSample (66556 - (37245 + i) + 1)) = 1862576886772049975964852763927 := by
  have hc : boundaryPieceBlock 66556 37245 3 289 227 = 1862576886772049975964852763927 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37247. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 160765863526806922097927329049870 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37248 through 37372.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (37248 + i + 1) *
      refinedSplineSample (66556 - (37248 + i) + 1)) = 77144568394309524978877161158536 := by
  have hc : boundaryPieceBlock 66556 37248 125 290 227 = 77144568394309524978877161158536 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37372. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 237910431921116447076804490208406 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37373 through 37375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (37373 + i + 1) *
      refinedSplineSample (66556 - (37373 + i) + 1)) = 1840267224495393104794739184567 := by
  have hc : boundaryPieceBlock 66556 37373 3 290 226 = 1840267224495393104794739184567 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37375. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 239750699145611840181599229392973 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37376 through 37500.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (37376 + i + 1) *
      refinedSplineSample (66556 - (37376 + i) + 1)) = 76203461510057519223820015556874 := by
  have hc : boundaryPieceBlock 66556 37376 125 291 226 = 76203461510057519223820015556874 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37500. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 315954160655669359405419244949847 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37501 through 37503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (37501 + i + 1) *
      refinedSplineSample (66556 - (37501 + i) + 1)) = 1817405804764975105058700342141 := by
  have hc : boundaryPieceBlock 66556 37501 3 291 225 = 1817405804764975105058700342141 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37503. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 317771566460434334510477945291988 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37504 through 37628.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (37504 + i + 1) *
      refinedSplineSample (66556 - (37504 + i) + 1)) = 75239610602332631132933179415094 := by
  have hc : boundaryPieceBlock 66556 37504 125 292 225 = 75239610602332631132933179415094 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37628. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 393011177062766965643411124707082 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37629 through 37631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (37629 + i + 1) *
      refinedSplineSample (66556 - (37629 + i) + 1)) = 1794004307830534033230999174178 := by
  have hc : boundaryPieceBlock 66556 37629 3 292 224 = 1794004307830534033230999174178 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37631. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 394805181370597499676642123881260 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37632 through 37756.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (37632 + i + 1) *
      refinedSplineSample (66556 - (37632 + i) + 1)) = 74253486536097575473420272411725 := by
  have hc : boundaryPieceBlock 66556 37632 125 293 224 = 74253486536097575473420272411725 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37756. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 469058667906695075150062396292985 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37757 through 37759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (37757 + i + 1) *
      refinedSplineSample (66556 - (37757 + i) + 1)) = 1770073638248295695026165676237 := by
  have hc : boundaryPieceBlock 66556 37757 3 293 223 = 1770073638248295695026165676237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37759. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 470828741544943370845088561969222 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37760 through 37884.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (37760 + i + 1) *
      refinedSplineSample (66556 - (37760 + i) + 1)) = 73245526487269431911873220539669 := by
  have hc : boundaryPieceBlock 66556 37760 125 294 223 = 73245526487269431911873220539669 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37884. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 544074268032212802756961782508891 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37885 through 37887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (37885 + i + 1) *
      refinedSplineSample (66556 - (37885 + i) + 1)) = 1745623858895291733362528833885 := by
  have hc : boundaryPieceBlock 66556 37885 3 294 222 = 1745623858895291733362528833885 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37887. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 545819891891108094490324311342776 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37888 through 38012.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (37888 + i + 1) *
      refinedSplineSample (66556 - (37888 + i) + 1)) = 72216129586103289835770120442162 := by
  have hc : boundaryPieceBlock 66556 37888 125 295 222 = 72216129586103289835770120442162 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38012. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 618036021477211384326094431784938 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38013 through 38015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (38013 + i + 1) *
      refinedSplineSample (66556 - (38013 + i) + 1)) = 1720664057337409361209033863167 := by
  have hc : boundaryPieceBlock 66556 38013 3 295 221 = 1720664057337409361209033863167 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38015. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 619756685534548793687303465648105 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66556 - (36992 + i) + 1)) = 619756685534548793687303465648105 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
