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
/-- Verify the signed convolution on indices 6272 through 6398.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -144689139989704940901505084 := by
  have hc : boundaryPieceBlock 66558 6272 127 48 469 = -144689139989704940901505084 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6399 through 6399.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (6399 + i + 1) *
      refinedSplineSample (66558 - (6399 + i) + 1)) = -1173755716052123012061694 := by
  have hc : boundaryPieceBlock 66558 6399 1 48 468 = -1173755716052123012061694 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6399. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -145862895705757063913566778 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6400 through 6526.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (6400 + i + 1) *
      refinedSplineSample (66558 - (6400 + i) + 1)) = -146803039179986197839144030 := by
  have hc : boundaryPieceBlock 66558 6400 127 49 468 = -146803039179986197839144030 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6526. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -292665934885743261752710808 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6527 through 6527.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (6527 + i + 1) *
      refinedSplineSample (66558 - (6527 + i) + 1)) = -1112019735321419782464980 := by
  have hc : boundaryPieceBlock 66558 6527 1 49 467 = -1112019735321419782464980 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6527. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -293777954621064681535175788 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6528 through 6654.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (6528 + i + 1) *
      refinedSplineSample (66558 - (6528 + i) + 1)) = -129208478521318370191753274 := by
  have hc : boundaryPieceBlock 66558 6528 127 50 467 = -129208478521318370191753274 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6654. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -422986433142383051726929062 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6655 through 6655.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (6655 + i + 1) *
      refinedSplineSample (66558 - (6655 + i) + 1)) = -896735169754903510021992 := by
  have hc : boundaryPieceBlock 66558 6655 1 50 466 = -896735169754903510021992 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6655. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -423883168312137955236951054 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6656 through 6782.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (6656 + i + 1) *
      refinedSplineSample (66558 - (6656 + i) + 1)) = -91688605569195732876956719 := by
  have hc : boundaryPieceBlock 66558 6656 127 51 466 = -91688605569195732876956719 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6782. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -515571773881333688113907773 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6783 through 6783.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (6783 + i + 1) *
      refinedSplineSample (66558 - (6783 + i) + 1)) = -524983549644354935873984 := by
  have hc : boundaryPieceBlock 66558 6783 1 51 465 = -524983549644354935873984 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6783. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -516096757430978043049781757 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6784 through 6910.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (6784 + i + 1) *
      refinedSplineSample (66558 - (6784 + i) + 1)) = -37386172153830158716275250 := by
  have hc : boundaryPieceBlock 66558 6784 127 52 465 = -37386172153830158716275250 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6910. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -553482929584808201766057007 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6911 through 6911.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (6911 + i + 1) *
      refinedSplineSample (66558 - (6911 + i) + 1)) = -46441876670382476853552 := by
  have hc : boundaryPieceBlock 66558 6911 1 52 464 = -46441876670382476853552 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 6911. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -553529371461478584242910559 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 6912 through 7038.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (6912 + i + 1) *
      refinedSplineSample (66558 - (6912 + i) + 1)) = 29954511295274375170495328 := by
  have hc : boundaryPieceBlock 66558 6912 127 53 464 = 29954511295274375170495328 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7038. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -523574860166204209072415231 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7039 through 7039.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (7039 + i + 1) *
      refinedSplineSample (66558 - (7039 + i) + 1)) = 532121882210880025316448 := by
  have hc : boundaryPieceBlock 66558 7039 1 53 463 = 532121882210880025316448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7039. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -523042738283993329047098783 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7040 through 7166.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (7040 + i + 1) *
      refinedSplineSample (66558 - (7040 + i) + 1)) = 107713702962651483649197095 := by
  have hc : boundaryPieceBlock 66558 7040 127 54 463 = 107713702962651483649197095 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7166. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -415329035321341845397901688 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7167 through 7167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (7167 + i + 1) *
      refinedSplineSample (66558 - (7167 + i) + 1)) = 1176149254140958753712797 := by
  have hc : boundaryPieceBlock 66558 7167 1 54 462 = 1176149254140958753712797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7167. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -414152886067200886644188891 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7168 through 7294.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (7168 + i + 1) *
      refinedSplineSample (66558 - (7168 + i) + 1)) = 195482504932000563733990635 := by
  have hc : boundaryPieceBlock 66558 7168 127 55 462 = 195482504932000563733990635 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7294. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -218670381135200322910198256 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 7295 through 7295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (7295 + i + 1) *
      refinedSplineSample (66558 - (7295 + i) + 1)) = 1898378973195933942345810 := by
  have hc : boundaryPieceBlock 66558 7295 1 55 461 = 1898378973195933942345810 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 6272 through 7295. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -216772002162004388967852446 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 6272 through 7295.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_96 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (6272 + i + 1) *
      refinedSplineSample (66558 - (6272 + i) + 1)) = -216772002162004388967852446 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
