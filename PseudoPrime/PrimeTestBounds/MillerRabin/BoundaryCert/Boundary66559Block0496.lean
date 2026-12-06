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
/-- Verify the signed convolution on indices 63616 through 63743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 128, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 60038588175310018463939382 := by
  have hc : boundaryPieceBlock 66559 63616 128 496 21 = 60038588175310018463939382 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63744 through 63871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 128, refinedSplineSample (63744 + i + 1) *
      refinedSplineSample (66559 - (63744 + i) + 1)) = 64424518294206289455594121 := by
  have hc : boundaryPieceBlock 66559 63744 128 497 20 = 64424518294206289455594121 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63871. -/
private theorem through1 : (∑ i ∈ Finset.range 256, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 124463106469516307919533503 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 63872 through 63999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 128, refinedSplineSample (63872 + i + 1) *
      refinedSplineSample (66559 - (63872 + i) + 1)) = 61324863672215829695654268 := by
  have hc : boundaryPieceBlock 66559 63872 128 498 19 = 61324863672215829695654268 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 63999. -/
private theorem through2 : (∑ i ∈ Finset.range 384, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 185787970141732137615187771 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64000 through 64127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 128, refinedSplineSample (64000 + i + 1) *
      refinedSplineSample (66559 - (64000 + i) + 1)) = 53440965037317208884624907 := by
  have hc : boundaryPieceBlock 66559 64000 128 499 18 = 53440965037317208884624907 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64127. -/
private theorem through3 : (∑ i ∈ Finset.range 512, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 239228935179049346499812678 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64128 through 64255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 128, refinedSplineSample (64128 + i + 1) *
      refinedSplineSample (66559 - (64128 + i) + 1)) = 43453070409593310725022264 := by
  have hc : boundaryPieceBlock 66559 64128 128 500 17 = 43453070409593310725022264 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64255. -/
private theorem through4 : (∑ i ∈ Finset.range 640, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 282682005588642657224834942 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64256 through 64383.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 128, refinedSplineSample (64256 + i + 1) *
      refinedSplineSample (66559 - (64256 + i) + 1)) = 29532709944026767442265825 := by
  have hc : boundaryPieceBlock 66559 64256 128 501 16 = 29532709944026767442265825 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64383. -/
private theorem through5 : (∑ i ∈ Finset.range 768, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 312214715532669424667100767 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64384 through 64511.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 128, refinedSplineSample (64384 + i + 1) *
      refinedSplineSample (66559 - (64384 + i) + 1)) = 10591036687433706011851583 := by
  have hc : boundaryPieceBlock 66559 64384 128 502 15 = 10591036687433706011851583 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64511. -/
private theorem through6 : (∑ i ∈ Finset.range 896, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 322805752220103130678952350 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64512 through 64639.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 128, refinedSplineSample (64512 + i + 1) *
      refinedSplineSample (66559 - (64512 + i) + 1)) = -11000253277567573336377320 := by
  have hc : boundaryPieceBlock 66559 64512 128 503 14 = -11000253277567573336377320 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64639. -/
private theorem through7 : (∑ i ∈ Finset.range 1024, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 311805498942535557342575030 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64640 through 64767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 128, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66559 - (64640 + i) + 1)) = -34564080149961486222631556 := by
  have hc : boundaryPieceBlock 66559 64640 128 504 13 = -34564080149961486222631556 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64767. -/
private theorem through8 : (∑ i ∈ Finset.range 1152, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 277241418792574071119943474 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64768 through 64895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 128, refinedSplineSample (64768 + i + 1) *
      refinedSplineSample (66559 - (64768 + i) + 1)) = -56520159489647681397889244 := by
  have hc : boundaryPieceBlock 66559 64768 128 505 12 = -56520159489647681397889244 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 64895. -/
private theorem through9 : (∑ i ∈ Finset.range 1280, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 220721259302926389722054230 := by
  rw [show (1280 : ℕ) = 1152 + 128 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64896 through 65023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 128, refinedSplineSample (64896 + i + 1) *
      refinedSplineSample (66559 - (64896 + i) + 1)) = -72724722129662752561086698 := by
  have hc : boundaryPieceBlock 66559 64896 128 506 11 = -72724722129662752561086698 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 65023. -/
private theorem through10 : (∑ i ∈ Finset.range 1408, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 147996537173263637160967532 := by
  rw [show (1408 : ℕ) = 1280 + 128 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65024 through 65151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 128, refinedSplineSample (65024 + i + 1) *
      refinedSplineSample (66559 - (65024 + i) + 1)) = -82108233171330359202581591 := by
  have hc : boundaryPieceBlock 66559 65024 128 507 10 = -82108233171330359202581591 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 65151. -/
private theorem through11 : (∑ i ∈ Finset.range 1536, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = 65888304001933277958385941 := by
  rw [show (1536 : ℕ) = 1408 + 128 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65152 through 65279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 128, refinedSplineSample (65152 + i + 1) *
      refinedSplineSample (66559 - (65152 + i) + 1)) = -79621371316013218644122129 := by
  have hc : boundaryPieceBlock 66559 65152 128 508 9 = -79621371316013218644122129 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 65279. -/
private theorem through12 : (∑ i ∈ Finset.range 1664, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -13733067314079940685736188 := by
  rw [show (1664 : ℕ) = 1536 + 128 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65280 through 65407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 128, refinedSplineSample (65280 + i + 1) *
      refinedSplineSample (66559 - (65280 + i) + 1)) = -61051239352628668126547556 := by
  have hc : boundaryPieceBlock 66559 65280 128 509 8 = -61051239352628668126547556 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 65407. -/
private theorem through13 : (∑ i ∈ Finset.range 1792, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -74784306666708608812283744 := by
  rw [show (1792 : ℕ) = 1664 + 128 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65408 through 65535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 128, refinedSplineSample (65408 + i + 1) *
      refinedSplineSample (66559 - (65408 + i) + 1)) = -27853342176465859895469382 := by
  have hc : boundaryPieceBlock 66559 65408 128 510 7 = -27853342176465859895469382 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 65535. -/
private theorem through14 : (∑ i ∈ Finset.range 1920, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -102637648843174468707753126 := by
  rw [show (1920 : ℕ) = 1792 + 128 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 128 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65536 through 65663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 128, refinedSplineSample (65536 + i + 1) *
      refinedSplineSample (66559 - (65536 + i) + 1)) = 15381749442328897359462860 := by
  have hc : boundaryPieceBlock 66559 65536 128 511 6 = 15381749442328897359462860 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 63616 through 65663. -/
private theorem through15 : (∑ i ∈ Finset.range 2048, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -87255899400845571348290266 := by
  rw [show (2048 : ℕ) = 1920 + 128 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66559 on indices 63616 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66559_block_496 :
    (∑ i ∈ Finset.range 2048, refinedSplineSample (63616 + i + 1) *
      refinedSplineSample (66559 - (63616 + i) + 1)) = -87255899400845571348290266 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
