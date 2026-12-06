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
/-- Verify the signed convolution on indices 64640 through 64764.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 125, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -34040023799292975524360089 := by
  have hc : boundaryPieceBlock 66556 64640 125 504 13 = -34040023799292975524360089 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64765 through 64767.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 3, refinedSplineSample (64765 + i + 1) *
      refinedSplineSample (66556 - (64765 + i) + 1)) = -1097446823665040743676740 := by
  have hc : boundaryPieceBlock 66556 64765 3 504 12 = -1097446823665040743676740 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64767. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -35137470622958016268036829 := by
  rw [show (128 : ℕ) = 125 + 3 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64768 through 64892.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 125, refinedSplineSample (64768 + i + 1) *
      refinedSplineSample (66556 - (64768 + i) + 1)) = -55430992594278015173525205 := by
  have hc : boundaryPieceBlock 66556 64768 125 505 12 = -55430992594278015173525205 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64892. -/
private theorem through2 : (∑ i ∈ Finset.range 253, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -90568463217236031441562034 := by
  rw [show (253 : ℕ) = 128 + 125 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64893 through 64895.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 3, refinedSplineSample (64893 + i + 1) *
      refinedSplineSample (66556 - (64893 + i) + 1)) = -1541082261580294151516374 := by
  have hc : boundaryPieceBlock 66556 64893 3 505 11 = -1541082261580294151516374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 64895. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -92109545478816325593078408 := by
  rw [show (256 : ℕ) = 253 + 3 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 64896 through 65020.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 125, refinedSplineSample (64896 + i + 1) *
      refinedSplineSample (66556 - (64896 + i) + 1)) = -71194293683232134877940346 := by
  have hc : boundaryPieceBlock 66556 64896 125 506 11 = -71194293683232134877940346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65020. -/
private theorem through4 : (∑ i ∈ Finset.range 381, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -163303839162048460471018754 := by
  rw [show (381 : ℕ) = 256 + 125 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65021 through 65023.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 3, refinedSplineSample (65021 + i + 1) *
      refinedSplineSample (66556 - (65021 + i) + 1)) = -1847946598064480425644013 := by
  have hc : boundaryPieceBlock 66556 65021 3 506 10 = -1847946598064480425644013 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65023. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -165151785760112940896662767 := by
  rw [show (384 : ℕ) = 381 + 3 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65024 through 65148.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 125, refinedSplineSample (65024 + i + 1) *
      refinedSplineSample (66556 - (65024 + i) + 1)) = -80272315025964778547867388 := by
  have hc : boundaryPieceBlock 66556 65024 125 507 10 = -80272315025964778547867388 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65148. -/
private theorem through6 : (∑ i ∈ Finset.range 509, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -245424100786077719444530155 := by
  rw [show (509 : ℕ) = 384 + 125 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65149 through 65151.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 3, refinedSplineSample (65149 + i + 1) *
      refinedSplineSample (66556 - (65149 + i) + 1)) = -1957237906267270653725127 := by
  have hc : boundaryPieceBlock 66556 65149 3 507 9 = -1957237906267270653725127 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65151. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -247381338692344990098255282 := by
  rw [show (512 : ℕ) = 509 + 3 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65152 through 65276.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 125, refinedSplineSample (65152 + i + 1) *
      refinedSplineSample (66556 - (65152 + i) + 1)) = -77675797544949925501747125 := by
  have hc : boundaryPieceBlock 66556 65152 125 508 9 = -77675797544949925501747125 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65276. -/
private theorem through8 : (∑ i ∈ Finset.range 637, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -325057136237294915600002407 := by
  rw [show (637 : ℕ) = 512 + 125 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65277 through 65279.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 3, refinedSplineSample (65277 + i + 1) *
      refinedSplineSample (66556 - (65277 + i) + 1)) = -1708355407694572490610737 := by
  have hc : boundaryPieceBlock 66556 65277 3 508 8 = -1708355407694572490610737 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65279. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -326765491644989488090613144 := by
  rw [show (640 : ℕ) = 637 + 3 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65280 through 65404.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 125, refinedSplineSample (65280 + i + 1) *
      refinedSplineSample (66556 - (65280 + i) + 1)) = -59351827639340537077494384 := by
  have hc : boundaryPieceBlock 66556 65280 125 509 8 = -59351827639340537077494384 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65404. -/
private theorem through10 : (∑ i ∈ Finset.range 765, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -386117319284330025168107528 := by
  rw [show (765 : ℕ) = 640 + 125 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65405 through 65407.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 3, refinedSplineSample (65405 + i + 1) *
      refinedSplineSample (66556 - (65405 + i) + 1)) = -1083237693529802679367169 := by
  have hc : boundaryPieceBlock 66556 65405 3 509 7 = -1083237693529802679367169 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65407. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -387200556977859827847474697 := by
  rw [show (768 : ℕ) = 765 + 3 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65408 through 65532.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 125, refinedSplineSample (65408 + i + 1) *
      refinedSplineSample (66556 - (65408 + i) + 1)) = -26774184849945445186321946 := by
  have hc : boundaryPieceBlock 66556 65408 125 510 7 = -26774184849945445186321946 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65532. -/
private theorem through12 : (∑ i ∈ Finset.range 893, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -413974741827805273033796643 := by
  rw [show (893 : ℕ) = 768 + 125 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65533 through 65535.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 3, refinedSplineSample (65533 + i + 1) *
      refinedSplineSample (66556 - (65533 + i) + 1)) = -162909728977928488215706 := by
  have hc : boundaryPieceBlock 66556 65533 3 510 6 = -162909728977928488215706 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65535. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -414137651556783201522012349 := by
  rw [show (896 : ℕ) = 893 + 3 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 125 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65536 through 65660.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 125, refinedSplineSample (65536 + i + 1) *
      refinedSplineSample (66556 - (65536 + i) + 1)) = 15546912514160419506152857 := by
  have hc : boundaryPieceBlock 66556 65536 125 511 6 = 15546912514160419506152857 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65660. -/
private theorem through14 : (∑ i ∈ Finset.range 1021, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -398590739042622782015859492 := by
  rw [show (1021 : ℕ) = 896 + 125 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 3 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 65661 through 65663.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 3, refinedSplineSample (65661 + i + 1) *
      refinedSplineSample (66556 - (65661 + i) + 1)) = 918774158264382739956377 := by
  have hc : boundaryPieceBlock 66556 65661 3 511 5 = 918774158264382739956377 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 64640 through 65663. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -397671964884358399275903115 := by
  rw [show (1024 : ℕ) = 1021 + 3 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66556 on indices 64640 through 65663.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66556_block_1008 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (64640 + i + 1) *
      refinedSplineSample (66556 - (64640 + i) + 1)) = -397671964884358399275903115 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
