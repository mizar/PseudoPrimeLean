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
/-- Verify the signed convolution on indices 63616 through 63742.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 59608007113217810946127957 := by
  have hc : boundaryPieceBlock 66558 63616 127 496 21 = 59608007113217810946127957 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63743 through 63743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (63743 + i + 1) *
      refinedSplineSample (66558 - (63743 + i) + 1)) = 496607503124931733046862 := by
  have hc : boundaryPieceBlock 66558 63743 1 496 20 = 496607503124931733046862 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63743. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 60104614616342742679174819 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63744 through 63870.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (63744 + i + 1) *
      refinedSplineSample (66558 - (63744 + i) + 1)) = 63931056596283788189421894 := by
  have hc : boundaryPieceBlock 66558 63744 127 497 20 = 63931056596283788189421894 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63870. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 124035671212626530868596713 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63871 through 63871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (63871 + i + 1) *
      refinedSplineSample (66558 - (63871 + i) + 1)) = 500689484415793442938680 := by
  have hc : boundaryPieceBlock 66558 63871 1 497 19 = 500689484415793442938680 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63871. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 124536360697042324311535393 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63872 through 63998.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (63872 + i + 1) *
      refinedSplineSample (66558 - (63872 + i) + 1)) = 60827168643066697254682427 := by
  have hc : boundaryPieceBlock 66558 63872 127 498 19 = 60827168643066697254682427 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63998. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 185363529340109021566217820 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63999 through 63999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (63999 + i + 1) *
      refinedSplineSample (66558 - (63999 + i) + 1)) = 450994839954704684466200 := by
  have hc : boundaryPieceBlock 66558 63999 1 498 18 = 450994839954704684466200 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63999. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 185814524180063726250684020 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64000 through 64126.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (64000 + i + 1) *
      refinedSplineSample (66558 - (64000 + i) + 1)) = 52992579688902290611536840 := by
  have hc : boundaryPieceBlock 66558 64000 127 499 18 = 52992579688902290611536840 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64126. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 238807103868966016862220860 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64127 through 64127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (64127 + i + 1) *
      refinedSplineSample (66558 - (64127 + i) + 1)) = 380380188905505407412640 := by
  have hc : boundaryPieceBlock 66558 64127 1 499 17 = 380380188905505407412640 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64127. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 239187484057871522269633500 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64128 through 64254.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (64128 + i + 1) *
      refinedSplineSample (66558 - (64128 + i) + 1)) = 43074812008977940800868195 := by
  have hc : boundaryPieceBlock 66558 64128 127 500 17 = 43074812008977940800868195 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64254. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 282262296066849463070501695 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64255 through 64255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (64255 + i + 1) *
      refinedSplineSample (66558 - (64255 + i) + 1)) = 292804317356690342924235 := by
  have hc : boundaryPieceBlock 66558 64255 1 500 16 = 292804317356690342924235 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64255. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 282555100384206153413425930 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64256 through 64382.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (64256 + i + 1) *
      refinedSplineSample (66558 - (64256 + i) + 1)) = 29241347691299673340043114 := by
  have hc : boundaryPieceBlock 66558 64256 127 501 16 = 29241347691299673340043114 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64382. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311796448075505826753469044 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64383 through 64383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (64383 + i + 1) *
      refinedSplineSample (66558 - (64383 + i) + 1)) = 161432564118356869255228 := by
  have hc : boundaryPieceBlock 66558 64383 1 501 15 = 161432564118356869255228 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64383. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311957880639624183622724272 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64384 through 64510.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (64384 + i + 1) *
      refinedSplineSample (66558 - (64384 + i) + 1)) = 10430121277257990636620024 := by
  have hc : boundaryPieceBlock 66558 64384 127 502 15 = 10430121277257990636620024 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64510. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 322388001916882174259344296 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64511 through 64511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (64511 + i + 1) *
      refinedSplineSample (66558 - (64511 + i) + 1)) = -732609288025102287954 := by
  have hc : boundaryPieceBlock 66558 64511 1 502 14 = -732609288025102287954 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64511. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 322387269307594149157056342 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64512 through 64638.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (64512 + i + 1) *
      refinedSplineSample (66558 - (64512 + i) + 1)) = -11000057803610998325517641 := by
  have hc : boundaryPieceBlock 66558 64512 127 503 14 = -11000057803610998325517641 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64638. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311387211503983150831538701 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64639 through 64639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (64639 + i + 1) *
      refinedSplineSample (66558 - (64639 + i) + 1)) = -174858907778197030448445 := by
  have hc : boundaryPieceBlock 66558 64639 1 503 13 = -174858907778197030448445 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64639. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311212352596204953801090256 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 63616 through 64639.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_992 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66558 - (63616 + i) + 1)) = 311212352596204953801090256 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
