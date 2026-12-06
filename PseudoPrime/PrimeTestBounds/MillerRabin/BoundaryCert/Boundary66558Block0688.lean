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

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44160 through 44286.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 8359071927227695553701208988897 := by
  have hc : boundaryPieceBlock 66558 44160 127 344 173 = 8359071927227695553701208988897 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44287 through 44287.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (44287 + i + 1) *
      refinedSplineSample (66558 - (44287 + i) + 1)) = 62060468614755129703856112289 := by
  have hc : boundaryPieceBlock 66558 44287 1 344 172 = 62060468614755129703856112289 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44287. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 8421132395842450683405065101186 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44288 through 44414.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (44288 + i + 1) *
      refinedSplineSample (66558 - (44288 + i) + 1)) = 7420689905995574385699566722512 := by
  have hc : boundaryPieceBlock 66558 44288 127 345 172 = 7420689905995574385699566722512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44414. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 15841822301838025069104631823698 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44415 through 44415.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (44415 + i + 1) *
      refinedSplineSample (66558 - (44415 + i) + 1)) = 54866653232727931246972681092 := by
  have hc : boundaryPieceBlock 66558 44415 1 345 171 = 54866653232727931246972681092 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44415. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 15896688955070753000351604504790 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44416 through 44542.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (44416 + i + 1) *
      refinedSplineSample (66558 - (44416 + i) + 1)) = 6532110939636481328049443945266 := by
  have hc : boundaryPieceBlock 66558 44416 127 346 171 = 6532110939636481328049443945266 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44542. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 22428799894707234328401048450056 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44543 through 44543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (44543 + i + 1) *
      refinedSplineSample (66558 - (44543 + i) + 1)) = 48067974749417723773754559693 := by
  have hc : boundaryPieceBlock 66558 44543 1 346 170 = 48067974749417723773754559693 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44543. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 22476867869456652052174803009749 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44544 through 44670.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (44544 + i + 1) *
      refinedSplineSample (66558 - (44544 + i) + 1)) = 5694005412734873804094028791588 := by
  have hc : boundaryPieceBlock 66558 44544 127 347 170 = 5694005412734873804094028791588 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44670. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 28170873282191525856268831801337 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44671 through 44671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (44671 + i + 1) *
      refinedSplineSample (66558 - (44671 + i) + 1)) = 41668633885820327693688943958 := by
  have hc : boundaryPieceBlock 66558 44671 1 347 169 = 41668633885820327693688943958 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44671. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 28212541916077346183962520745295 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44672 through 44798.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (44672 + i + 1) *
      refinedSplineSample (66558 - (44672 + i) + 1)) = 4906743474626565354937093286947 := by
  have hc : boundaryPieceBlock 66558 44672 127 348 169 = 4906743474626565354937093286947 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44798. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 33119285390703911538899614032242 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44799 through 44799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (44799 + i + 1) *
      refinedSplineSample (66558 - (44799 + i) + 1)) = 35670331396466897278688355392 := by
  have hc : boundaryPieceBlock 66558 44799 1 348 168 = 35670331396466897278688355392 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44799. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 33154955722100378436178302387634 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44800 through 44926.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (44800 + i + 1) *
      refinedSplineSample (66558 - (44800 + i) + 1)) = 4170455332692125566226870621517 := by
  have hc : boundaryPieceBlock 66558 44800 127 349 168 = 4170455332692125566226870621517 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44926. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 37325411054792504002405173009151 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44927 through 44927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (44927 + i + 1) *
      refinedSplineSample (66558 - (44927 + i) + 1)) = 30073553554595551806653931941 := by
  have hc : boundaryPieceBlock 66558 44927 1 349 167 = 30073553554595551806653931941 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 44927. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 37355484608347099554211826941092 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 44928 through 45054.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (44928 + i + 1) *
      refinedSplineSample (66558 - (44928 + i) + 1)) = 3485150835646049672518267100741 := by
  have hc : boundaryPieceBlock 66558 44928 127 350 167 = 3485150835646049672518267100741 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45054. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 40840635443993149226730094041833 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45055 through 45055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (45055 + i + 1) *
      refinedSplineSample (66558 - (45055 + i) + 1)) = 24877916275191931474589823975 := by
  have hc : boundaryPieceBlock 66558 45055 1 350 166 = 24877916275191931474589823975 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45055. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 40865513360268341158204683865808 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45056 through 45182.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (45056 + i + 1) *
      refinedSplineSample (66558 - (45056 + i) + 1)) = 2850667800796421072471030704884 := by
  have hc : boundaryPieceBlock 66558 45056 127 351 166 = 2850667800796421072471030704884 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45182. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 43716181161064762230675714570692 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 45183 through 45183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (45183 + i + 1) *
      refinedSplineSample (66558 - (45183 + i) + 1)) = 20081230953759564579700248668 := by
  have hc : boundaryPieceBlock 66558 45183 1 351 165 = 20081230953759564579700248668 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 44160 through 45183. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 43736262392018521795255414819360 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 44160 through 45183.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_688 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (44160 + i + 1) *
      refinedSplineSample (66558 - (44160 + i) + 1)) = 43736262392018521795255414819360 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
