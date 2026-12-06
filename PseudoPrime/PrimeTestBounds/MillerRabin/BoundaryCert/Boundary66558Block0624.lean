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
/-- Verify the signed convolution on indices 40064 through 40190.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 52508903796719586054054092834010 := by
  have hc : boundaryPieceBlock 66558 40064 127 312 205 = 52508903796719586054054092834010 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40191 through 40191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (40191 + i + 1) *
      refinedSplineSample (66558 - (40191 + i) + 1)) = 407973394402033722784243466783 := by
  have hc : boundaryPieceBlock 66558 40191 1 312 204 = 407973394402033722784243466783 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40191. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 52916877191121619776838336300793 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40192 through 40318.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (40192 + i + 1) *
      refinedSplineSample (66558 - (40192 + i) + 1)) = 51110655931411629537820343540165 := by
  have hc : boundaryPieceBlock 66558 40192 127 313 204 = 51110655931411629537820343540165 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40318. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 104027533122533249314658679840958 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40319 through 40319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (40319 + i + 1) *
      refinedSplineSample (66558 - (40319 + i) + 1)) = 396896678847888215403549274680 := by
  have hc : boundaryPieceBlock 66558 40319 1 313 203 = 396896678847888215403549274680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40319. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 104424429801381137530062229115638 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40320 through 40446.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (40320 + i + 1) *
      refinedSplineSample (66558 - (40320 + i) + 1)) = 49695654566431821427742580448645 := by
  have hc : boundaryPieceBlock 66558 40320 127 314 203 = 49695654566431821427742580448645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40446. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 154120084367812958957804809564283 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40447 through 40447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (40447 + i + 1) *
      refinedSplineSample (66558 - (40447 + i) + 1)) = 385690977480910747336993763737 := by
  have hc : boundaryPieceBlock 66558 40447 1 314 202 = 385690977480910747336993763737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40447. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 154505775345293869705141803328020 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40448 through 40574.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (40448 + i + 1) *
      refinedSplineSample (66558 - (40448 + i) + 1)) = 48264709692538508295257485242270 := by
  have hc : boundaryPieceBlock 66558 40448 127 315 202 = 48264709692538508295257485242270 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40574. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 202770485037832378000399288570290 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40575 through 40575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (40575 + i + 1) *
      refinedSplineSample (66558 - (40575 + i) + 1)) = 374363331415612416416352101509 := by
  have hc : boundaryPieceBlock 66558 40575 1 315 201 = 374363331415612416416352101509 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40575. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 203144848369247990416815640671799 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40576 through 40702.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (40576 + i + 1) *
      refinedSplineSample (66558 - (40576 + i) + 1)) = 46818746168219266352547183320732 := by
  have hc : boundaryPieceBlock 66558 40576 127 316 201 = 46818746168219266352547183320732 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40702. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 249963594537467256769362823992531 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40703 through 40703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (40703 + i + 1) *
      refinedSplineSample (66558 - (40703 + i) + 1)) = 362921195592045532821893997240 := by
  have hc : boundaryPieceBlock 66558 40703 1 316 200 = 362921195592045532821893997240 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40703. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 250326515733059302302184717989771 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40704 through 40830.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (40704 + i + 1) *
      refinedSplineSample (66558 - (40704 + i) + 1)) = 45358737124422149506716973551965 := by
  have hc : boundaryPieceBlock 66558 40704 127 317 200 = 45358737124422149506716973551965 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40830. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 295685252857481451808901691541736 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40831 through 40831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (40831 + i + 1) *
      refinedSplineSample (66558 - (40831 + i) + 1)) = 351372571679963449815450088500 := by
  have hc : boundaryPieceBlock 66558 40831 1 317 199 = 351372571679963449815450088500 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40831. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 296036625429161415258717141630236 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40832 through 40958.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (40832 + i + 1) *
      refinedSplineSample (66558 - (40832 + i) + 1)) = 43885814202893799200427175949490 := by
  have hc : boundaryPieceBlock 66558 40832 127 318 199 = 43885814202893799200427175949490 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40958. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 339922439632055214459144317579726 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40959 through 40959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (40959 + i + 1) *
      refinedSplineSample (66558 - (40959 + i) + 1)) = 339727415866808660757641698596 := by
  have hc : boundaryPieceBlock 66558 40959 1 318 198 = 339727415866808660757641698596 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40959. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 340262167047922023119901959278322 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40960 through 41086.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (40960 + i + 1) *
      refinedSplineSample (66558 - (40960 + i) + 1)) = 42401387338474627726926309550615 := by
  have hc : boundaryPieceBlock 66558 40960 127 319 198 = 42401387338474627726926309550615 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 41086. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 382663554386396650846828268828937 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41087 through 41087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (41087 + i + 1) *
      refinedSplineSample (66558 - (41087 + i) + 1)) = 327997855459535163523179317157 := by
  have hc : boundaryPieceBlock 66558 41087 1 319 197 = 327997855459535163523179317157 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 41087. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 382991552241856186010351448146094 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66558 - (40064 + i) + 1)) = 382991552241856186010351448146094 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
