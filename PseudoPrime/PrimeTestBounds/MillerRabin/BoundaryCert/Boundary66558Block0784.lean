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
/-- Verify the signed convolution on indices 50304 through 50430.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 222693579457527236934916116949 := by
  have hc : boundaryPieceBlock 66558 50304 127 392 125 = 222693579457527236934916116949 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50431 through 50431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (50431 + i + 1) *
      refinedSplineSample (66558 - (50431 + i) + 1)) = 1712589988553347584377638323 := by
  have hc : boundaryPieceBlock 66558 50431 1 392 124 = 1712589988553347584377638323 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50431. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 224406169446080584519293755272 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50432 through 50558.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (50432 + i + 1) *
      refinedSplineSample (66558 - (50432 + i) + 1)) = 210752410433381849532355474254 := by
  have hc : boundaryPieceBlock 66558 50432 127 393 124 = 210752410433381849532355474254 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50558. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 435158579879462434051649229526 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50559 through 50559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (50559 + i + 1) *
      refinedSplineSample (66558 - (50559 + i) + 1)) = 1600856499020712374134535184 := by
  have hc : boundaryPieceBlock 66558 50559 1 393 123 = 1600856499020712374134535184 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50559. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 436759436378483146425783764710 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50560 through 50686.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (50560 + i + 1) *
      refinedSplineSample (66558 - (50560 + i) + 1)) = 194654989719943166539102907477 := by
  have hc : boundaryPieceBlock 66558 50560 127 394 123 = 194654989719943166539102907477 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50686. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 631414426098426312964886672187 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50687 through 50687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (50687 + i + 1) *
      refinedSplineSample (66558 - (50687 + i) + 1)) = 1460460480411092350809738852 := by
  have hc : boundaryPieceBlock 66558 50687 1 394 122 = 1460460480411092350809738852 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50687. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 632874886578837405315696411039 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50688 through 50814.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (50688 + i + 1) *
      refinedSplineSample (66558 - (50688 + i) + 1)) = 175441578902031102911576506738 := by
  have hc : boundaryPieceBlock 66558 50688 127 395 122 = 175441578902031102911576506738 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50814. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 808316465480868508227272917777 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50815 through 50815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (50815 + i + 1) *
      refinedSplineSample (66558 - (50815 + i) + 1)) = 1299645209424611041195067172 := by
  have hc : boundaryPieceBlock 66558 50815 1 395 121 = 1299645209424611041195067172 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50815. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 809616110690293119268467984949 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50816 through 50942.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (50816 + i + 1) *
      refinedSplineSample (66558 - (50816 + i) + 1)) = 154145213047372902362969978561 := by
  have hc : boundaryPieceBlock 66558 50816 127 396 121 = 154145213047372902362969978561 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50942. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 963761323737666021631437963510 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50943 through 50943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (50943 + i + 1) *
      refinedSplineSample (66558 - (50943 + i) + 1)) = 1126386551683679857641013440 := by
  have hc : boundaryPieceBlock 66558 50943 1 396 120 = 1126386551683679857641013440 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 50943. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 964887710289349701489078976950 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 50944 through 51070.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (50944 + i + 1) *
      refinedSplineSample (66558 - (50944 + i) + 1)) = 131752743447097651702880400832 := by
  have hc : boundaryPieceBlock 66558 50944 127 397 120 = 131752743447097651702880400832 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51070. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1096640453736447353191959377782 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51071 through 51071.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (51071 + i + 1) *
      refinedSplineSample (66558 - (51071 + i) + 1)) = 948211332879854519300365948 := by
  have hc : boundaryPieceBlock 66558 51071 1 397 119 = 948211332879854519300365948 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51071. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1097588665069327207711259743730 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51072 through 51198.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (51072 + i + 1) *
      refinedSplineSample (66558 - (51072 + i) + 1)) = 109176399994431584230826022201 := by
  have hc : boundaryPieceBlock 66558 51072 127 398 119 = 109176399994431584230826022201 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51198. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1206765065063758791942085765931 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51199 through 51199.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (51199 + i + 1) *
      refinedSplineSample (66558 - (51199 + i) + 1)) = 771927140520804251984819496 := by
  have hc : boundaryPieceBlock 66558 51199 1 398 118 = 771927140520804251984819496 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51199. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1207536992204279596194070585427 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51200 through 51326.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (51200 + i + 1) *
      refinedSplineSample (66558 - (51200 + i) + 1)) = 87229934193822565190014957732 := by
  have hc : boundaryPieceBlock 66558 51200 127 399 118 = 87229934193822565190014957732 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51326. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1294766926398102161384085543159 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 51327 through 51327.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (51327 + i + 1) *
      refinedSplineSample (66558 - (51327 + i) + 1)) = 603513913880905355153957160 := by
  have hc : boundaryPieceBlock 66558 51327 1 399 117 = 603513913880905355153957160 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 50304 through 51327. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1295370440311983066739239500319 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 50304 through 51327.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_784 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (50304 + i + 1) *
      refinedSplineSample (66558 - (50304 + i) + 1)) = 1295370440311983066739239500319 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
