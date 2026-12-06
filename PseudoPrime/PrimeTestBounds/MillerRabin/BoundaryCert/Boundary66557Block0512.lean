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
/-- Verify the signed convolution on indices 32896 through 33021.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 93170552510466301798382543974052 := by
  have hc : boundaryPieceBlock 66557 32896 126 256 261 = 93170552510466301798382543974052 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33022 through 33023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (33022 + i + 1) *
      refinedSplineSample (66557 - (33022 + i) + 1)) = 1479500654764761408013603964160 := by
  have hc : boundaryPieceBlock 66557 33022 2 256 260 = 1479500654764761408013603964160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33023. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 94650053165231063206396147938212 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33024 through 33149.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (33024 + i + 1) *
      refinedSplineSample (66557 - (33024 + i) + 1)) = 93235757814296789503727712876232 := by
  have hc : boundaryPieceBlock 66557 33024 126 257 260 = 93235757814296789503727712876232 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33149. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 187885810979527852710123860814444 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33150 through 33151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (33150 + i + 1) *
      refinedSplineSample (66557 - (33150 + i) + 1)) = 1480277114057757552545421126788 := by
  have hc : boundaryPieceBlock 66557 33150 2 257 259 = 1480277114057757552545421126788 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33151. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 189366088093585610262669281941232 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33152 through 33277.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (33152 + i + 1) *
      refinedSplineSample (66557 - (33152 + i) + 1)) = 93268375956286633897348970196316 := by
  have hc : boundaryPieceBlock 66557 33152 126 258 259 = 93268375956286633897348970196316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33277. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 282634464049872244160018252137548 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33278 through 33279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (33278 + i + 1) *
      refinedSplineSample (66557 - (33278 + i) + 1)) = 1480536069604936938903955498860 := by
  have hc : boundaryPieceBlock 66557 33278 2 258 258 = 1480536069604936938903955498860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33279. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 284115000119477181098922207636408 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33280 through 33405.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (33280 + i + 1) *
      refinedSplineSample (66557 - (33280 + i) + 1)) = 93268375956286633897348970196316 := by
  have hc : boundaryPieceBlock 66557 33280 126 259 258 = 93268375956286633897348970196316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33405. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 377383376075763814996271177832724 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33406 through 33407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (33406 + i + 1) *
      refinedSplineSample (66557 - (33406 + i) + 1)) = 1480277114057757552545421126788 := by
  have hc : boundaryPieceBlock 66557 33406 2 259 257 = 1480277114057757552545421126788 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33407. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 378863653189821572548816598959512 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33408 through 33533.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (33408 + i + 1) *
      refinedSplineSample (66557 - (33408 + i) + 1)) = 93235757814296789503727712876232 := by
  have hc : boundaryPieceBlock 66557 33408 126 260 257 = 93235757814296789503727712876232 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33533. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 472099411004118362052544311835744 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33534 through 33535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (33534 + i + 1) *
      refinedSplineSample (66557 - (33534 + i) + 1)) = 1479500654764761408013603964160 := by
  have hc : boundaryPieceBlock 66557 33534 2 260 256 = 1479500654764761408013603964160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33535. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 473578911658883123460557915799904 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33536 through 33661.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (33536 + i + 1) *
      refinedSplineSample (66557 - (33536 + i) + 1)) = 93170552510466301798382543974052 := by
  have hc : boundaryPieceBlock 66557 33536 126 261 256 = 93170552510466301798382543974052 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33661. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 566749464169349425258940459773956 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33662 through 33663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (33662 + i + 1) *
      refinedSplineSample (66557 - (33662 + i) + 1)) = 1478207248852128811684622250509 := by
  have hc : boundaryPieceBlock 66557 33662 2 261 255 = 1478207248852128811684622250509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33663. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 568227671418201554070625082024465 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33664 through 33789.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (33664 + i + 1) *
      refinedSplineSample (66557 - (33664 + i) + 1)) = 93072813232784148311549527968872 := by
  have hc : boundaryPieceBlock 66557 33664 126 262 255 = 93072813232784148311549527968872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33789. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 661300484650985702382174609993337 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33790 through 33791.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (33790 + i + 1) *
      refinedSplineSample (66557 - (33790 + i) + 1)) = 1476398049302165327760876831942 := by
  have hc : boundaryPieceBlock 66557 33790 2 262 254 = 1476398049302165327760876831942 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33791. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 662776882700287867709935486825279 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33792 through 33917.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (33792 + i + 1) *
      refinedSplineSample (66557 - (33792 + i) + 1)) = 92942627953957276098252084229516 := by
  have hc : boundaryPieceBlock 66557 33792 126 263 254 = 92942627953957276098252084229516 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33917. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 755719510654245143808187571054795 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 33918 through 33919.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (33918 + i + 1) *
      refinedSplineSample (66557 - (33918 + i) + 1)) = 1474074582142102288911368567568 := by
  have hc : boundaryPieceBlock 66557 33918 2 263 253 = 1474074582142102288911368567568 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 32896 through 33919. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 757193585236387246097098939622363 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 32896 through 33919.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_512 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (32896 + i + 1) *
      refinedSplineSample (66557 - (32896 + i) + 1)) = 757193585236387246097098939622363 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
