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
/-- Verify the signed convolution on indices 39040 through 39166.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 63036238612913711764478524851632 := by
  have hc : boundaryPieceBlock 66558 39040 127 304 213 = 63036238612913711764478524851632 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39167 through 39167.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (39167 + i + 1) *
      refinedSplineSample (66558 - (39167 + i) + 1)) = 491455262584135416833259108060 := by
  have hc : boundaryPieceBlock 66558 39167 1 304 212 = 491455262584135416833259108060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39167. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 63527693875497847181311783959692 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39168 through 39294.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (39168 + i + 1) *
      refinedSplineSample (66558 - (39168 + i) + 1)) = 61786933221099657340011456550364 := by
  have hc : boundaryPieceBlock 66558 39168 127 305 212 = 61786933221099657340011456550364 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39294. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 125314627096597504521323240510056 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39295 through 39295.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (39295 + i + 1) *
      refinedSplineSample (66558 - (39295 + i) + 1)) = 481541656621061837119251672289 := by
  have hc : boundaryPieceBlock 66558 39295 1 305 211 = 481541656621061837119251672289 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39295. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 125796168753218566358442492182345 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39296 through 39422.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (39296 + i + 1) *
      refinedSplineSample (66558 - (39296 + i) + 1)) = 60518235020999562138883758455105 := by
  have hc : boundaryPieceBlock 66558 39296 127 306 211 = 60518235020999562138883758455105 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39422. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 186314403774218128497326250637450 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39423 through 39423.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (39423 + i + 1) *
      refinedSplineSample (66558 - (39423 + i) + 1)) = 471475944364013243322149849910 := by
  have hc : boundaryPieceBlock 66558 39423 1 306 210 = 471475944364013243322149849910 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39423. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 186785879718582141740648400487360 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39424 through 39550.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (39424 + i + 1) *
      refinedSplineSample (66558 - (39424 + i) + 1)) = 59230280775531442094857100694408 := by
  have hc : boundaryPieceBlock 66558 39424 127 307 210 = 59230280775531442094857100694408 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39550. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 246016160494113583835505501181768 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39551 through 39551.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (39551 + i + 1) *
      refinedSplineSample (66558 - (39551 + i) + 1)) = 461259098375502617632164600498 := by
  have hc : boundaryPieceBlock 66558 39551 1 307 209 = 461259098375502617632164600498 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39551. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 246477419592489086453137665782266 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39552 through 39678.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (39552 + i + 1) *
      refinedSplineSample (66558 - (39552 + i) + 1)) = 57923205969865881548487855008374 := by
  have hc : boundaryPieceBlock 66558 39552 127 308 209 = 57923205969865881548487855008374 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39678. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 304400625562354968001625520790640 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39679 through 39679.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (39679 + i + 1) *
      refinedSplineSample (66558 - (39679 + i) + 1)) = 450892364438950991809488709723 := by
  have hc : boundaryPieceBlock 66558 39679 1 308 208 = 450892364438950991809488709723 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39679. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 304851517926793918993435009500363 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39680 through 39806.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (39680 + i + 1) *
      refinedSplineSample (66558 - (39680 + i) + 1)) = 56597216733594661511555913570537 := by
  have hc : boundaryPieceBlock 66558 39680 127 309 208 = 56597216733594661511555913570537 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39806. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 361448734660388580504990923070900 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39807 through 39807.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (39807 + i + 1) *
      refinedSplineSample (66558 - (39807 + i) + 1)) = 440377774539181479614455541154 := by
  have hc : boundaryPieceBlock 66558 39807 1 309 207 = 440377774539181479614455541154 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39807. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 361889112434927761984605378612054 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39808 through 39934.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (39808 + i + 1) *
      refinedSplineSample (66558 - (39808 + i) + 1)) = 55252618168167770411602247000529 := by
  have hc : boundaryPieceBlock 66558 39808 127 310 207 = 55252618168167770411602247000529 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39934. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 417141730603095532396207625612583 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39935 through 39935.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (39935 + i + 1) *
      refinedSplineSample (66558 - (39935 + i) + 1)) = 429718007902818872825353611385 := by
  have hc : boundaryPieceBlock 66558 39935 1 310 206 = 429718007902818872825353611385 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 39935. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 417571448610998351269032979223968 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 39936 through 40062.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (39936 + i + 1) *
      refinedSplineSample (66558 - (39936 + i) + 1)) = 53889730166932804787583836861481 := by
  have hc : boundaryPieceBlock 66558 39936 127 311 206 = 53889730166932804787583836861481 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40062. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 471461178777931156056616816085449 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40063 through 40063.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (40063 + i + 1) *
      refinedSplineSample (66558 - (40063 + i) + 1)) = 418915448181789423868593195874 := by
  have hc : boundaryPieceBlock 66558 40063 1 311 205 = 418915448181789423868593195874 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 39040 through 40063. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 471880094226112945480485409281323 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 39040 through 40063.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_608 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (39040 + i + 1) *
      refinedSplineSample (66558 - (39040 + i) + 1)) = 471880094226112945480485409281323 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
