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
/-- Verify the signed convolution on indices 39040 through 39167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 63537553713474148193477914246442 := by
  have hc : boundaryPieceBlock 66559 39040 128 304 213 = 63537553713474148193477914246442 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39168 through 39295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (39168 + i + 1) *
      refinedSplineSample (66559 - (39168 + i) + 1)) = 62278423003816974941805644233719 := by
  have hc : boundaryPieceBlock 66559 39168 128 305 212 = 62278423003816974941805644233719 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39295. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 125815976717291123135283558480161 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39296 through 39423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (39296 + i + 1) *
      refinedSplineSample (66559 - (39296 + i) + 1)) = 60999748608827140853502174511937 := by
  have hc : boundaryPieceBlock 66559 39296 128 306 211 = 60999748608827140853502174511937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39423. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 186815725326118263988785732992098 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39424 through 39551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (39424 + i + 1) *
      refinedSplineSample (66559 - (39424 + i) + 1)) = 59701668510079383184568779173571 := by
  have hc : boundaryPieceBlock 66559 39424 128 307 210 = 59701668510079383184568779173571 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39551. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 246517393836197647173354512165669 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39552 through 39679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (39552 + i + 1) *
      refinedSplineSample (66559 - (39552 + i) + 1)) = 58384319192205570944592985970584 := by
  have hc : boundaryPieceBlock 66559 39552 128 308 209 = 58384319192205570944592985970584 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39679. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 304901713028403218117947498136253 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39680 through 39807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (39680 + i + 1) *
      refinedSplineSample (66559 - (39680 + i) + 1)) = 57047908068512102090041130053452 := by
  have hc : boundaryPieceBlock 66559 39680 128 309 208 = 57047908068512102090041130053452 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39807. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 361949621096915320207988628189705 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39808 through 39935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (39808 + i + 1) *
      refinedSplineSample (66559 - (39808 + i) + 1)) = 55692742319173460500896710814340 := by
  have hc : boundaryPieceBlock 66559 39808 128 310 207 = 55692742319173460500896710814340 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39935. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 417642363416088780708885339004045 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39936 through 40063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (39936 + i + 1) *
      refinedSplineSample (66559 - (39936 + i) + 1)) = 54319144559567477465913811254503 := by
  have hc : boundaryPieceBlock 66559 39936 128 311 206 = 54319144559567477465913811254503 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40063. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 471961507975656258174799150258548 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40064 through 40191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66559 - (40064 + i) + 1)) = 52927468282368568737254834165180 := by
  have hc : boundaryPieceBlock 66559 40064 128 312 205 = 52927468282368568737254834165180 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40191. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 524888976258024826912053984423728 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40192 through 40319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (40192 + i + 1) *
      refinedSplineSample (66559 - (40192 + i) + 1)) = 51518233714143297251494395435395 := by
  have hc : boundaryPieceBlock 66559 40192 128 313 204 = 51518233714143297251494395435395 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40319. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 576407209972168124163548379859123 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40320 through 40447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (40320 + i + 1) *
      refinedSplineSample (66559 - (40320 + i) + 1)) = 50092113741484625338813217483114 := by
  have hc : boundaryPieceBlock 66559 40320 128 314 203 = 50092113741484625338813217483114 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40447. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 626499323713652749502361597342237 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40448 through 40575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (40448 + i + 1) *
      refinedSplineSample (66559 - (40448 + i) + 1)) = 48649924093774531663300852622173 := by
  have hc : boundaryPieceBlock 66559 40448 128 315 202 = 48649924093774531663300852622173 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40575. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 675149247807427281165662449964410 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40576 through 40703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (40576 + i + 1) *
      refinedSplineSample (66559 - (40576 + i) + 1)) = 47192596743122121899230147891276 := by
  have hc : boundaryPieceBlock 66559 40576 128 316 201 = 47192596743122121899230147891276 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40703. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 722341844550549403064892597855686 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40704 through 40831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (40704 + i + 1) *
      refinedSplineSample (66559 - (40704 + i) + 1)) = 45721112334140528258728272160956 := by
  have hc : boundaryPieceBlock 66559 40704 128 317 200 = 45721112334140528258728272160956 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40831. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 768062956884689931323620870016642 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40832 through 40959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (40832 + i + 1) *
      refinedSplineSample (66559 - (40832 + i) + 1)) = 44236610572267972723827150673546 := by
  have hc : boundaryPieceBlock 66559 40832 128 318 199 = 44236610572267972723827150673546 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40959. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 812299567456957904047448020690188 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40960 through 41087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (40960 + i + 1) *
      refinedSplineSample (66559 - (40960 + i) + 1)) = 42740511452310776295214452337187 := by
  have hc : boundaryPieceBlock 66559 40960 128 319 198 = 42740511452310776295214452337187 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 41087. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 855040078909268680342662473027375 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 39040 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_304 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66559 - (39040 + i) + 1)) = 855040078909268680342662473027375 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
