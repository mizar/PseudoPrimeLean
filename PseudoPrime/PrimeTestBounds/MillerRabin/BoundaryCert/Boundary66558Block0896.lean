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
/-- Verify the signed convolution on indices 57472 through 57598.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -191192889250972329651357338 := by
  have hc : boundaryPieceBlock 66558 57472 127 448 69 = -191192889250972329651357338 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57599 through 57599.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (57599 + i + 1) *
      refinedSplineSample (66558 - (57599 + i) + 1)) = -1983308929741903337125557 := by
  have hc : boundaryPieceBlock 66558 57599 1 448 68 = -1983308929741903337125557 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57599. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -193176198180714232988482895 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57600 through 57726.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (57600 + i + 1) *
      refinedSplineSample (66558 - (57600 + i) + 1)) = -211538549404880746991974968 := by
  have hc : boundaryPieceBlock 66558 57600 127 449 68 = -211538549404880746991974968 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57726. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -404714747585594979980457863 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57727 through 57727.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (57727 + i + 1) *
      refinedSplineSample (66558 - (57727 + i) + 1)) = -1206934283744486379032832 := by
  have hc : boundaryPieceBlock 66558 57727 1 449 67 = -1206934283744486379032832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57727. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -405921681869339466359490695 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57728 through 57854.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (57728 + i + 1) *
      refinedSplineSample (66558 - (57728 + i) + 1)) = -113392015759350623436921855 := by
  have hc : boundaryPieceBlock 66558 57728 127 450 67 = -113392015759350623436921855 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57854. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -519313697628690089796412550 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57855 through 57855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (57855 + i + 1) *
      refinedSplineSample (66558 - (57855 + i) + 1)) = -663861924367271059617678 := by
  have hc : boundaryPieceBlock 66558 57855 1 450 66 = -663861924367271059617678 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57855. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -519977559553057360856030228 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57856 through 57982.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (57856 + i + 1) *
      refinedSplineSample (66558 - (57856 + i) + 1)) = -100338944055760720004825635 := by
  have hc : boundaryPieceBlock 66558 57856 127 451 66 = -100338944055760720004825635 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57982. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -620316503608818080860855863 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57983 through 57983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (57983 + i + 1) *
      refinedSplineSample (66558 - (57983 + i) + 1)) = -872059740006606115547682 := by
  have hc : boundaryPieceBlock 66558 57983 1 451 65 = -872059740006606115547682 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 57983. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -621188563348824686976403545 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 57984 through 58110.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (57984 + i + 1) *
      refinedSplineSample (66558 - (57984 + i) + 1)) = -59049629078727012597101758 := by
  have hc : boundaryPieceBlock 66558 57984 127 452 65 = -59049629078727012597101758 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58110. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -680238192427551699573505303 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58111 through 58111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (58111 + i + 1) *
      refinedSplineSample (66558 - (58111 + i) + 1)) = 159243814488545513234130 := by
  have hc : boundaryPieceBlock 66558 58111 1 452 64 = 159243814488545513234130 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58111. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -680078948613063154060271173 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58112 through 58238.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (58112 + i + 1) *
      refinedSplineSample (66558 - (58112 + i) + 1)) = 167162696947592848251011386 := by
  have hc : boundaryPieceBlock 66558 58112 127 453 64 = 167162696947592848251011386 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58238. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -512916251665470305809259787 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58239 through 58239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (58239 + i + 1) *
      refinedSplineSample (66558 - (58239 + i) + 1)) = 2514687825530453660112674 := by
  have hc : boundaryPieceBlock 66558 58239 1 453 63 = 2514687825530453660112674 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58239. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -510401563839939852149147113 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58240 through 58366.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (58240 + i + 1) *
      refinedSplineSample (66558 - (58240 + i) + 1)) = 429407674614382404583023620 := by
  have hc : boundaryPieceBlock 66558 58240 127 454 63 = 429407674614382404583023620 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58366. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -80993889225557447566123493 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58367 through 58367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (58367 + i + 1) *
      refinedSplineSample (66558 - (58367 + i) + 1)) = 4076665483260105169802280 := by
  have hc : boundaryPieceBlock 66558 58367 1 454 62 = 4076665483260105169802280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58367. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = -76917223742297342396321213 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58368 through 58494.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (58368 + i + 1) *
      refinedSplineSample (66558 - (58368 + i) + 1)) = 544994992641302374291328466 := by
  have hc : boundaryPieceBlock 66558 58368 127 455 62 = 544994992641302374291328466 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58494. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = 468077768899005031895007253 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58495 through 58495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (58495 + i + 1) *
      refinedSplineSample (66558 - (58495 + i) + 1)) = 4417399994382843624781506 := by
  have hc : boundaryPieceBlock 66558 58495 1 455 61 = 4417399994382843624781506 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 57472 through 58495. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = 472495168893387875519788759 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 57472 through 58495.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_896 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (57472 + i + 1) *
      refinedSplineSample (66558 - (57472 + i) + 1)) = 472495168893387875519788759 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
