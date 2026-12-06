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

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25728 through 25853.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 44996443081958209267088532752295 := by
  have hc : boundaryPieceBlock 66557 25728 126 200 317 = 44996443081958209267088532752295 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25854 through 25855.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (25854 + i + 1) *
      refinedSplineSample (66557 - (25854 + i) + 1)) = 725760844597935583051893326956 := by
  have hc : boundaryPieceBlock 66557 25854 2 200 316 = 725760844597935583051893326956 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25855. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 45722203926556144850140426079251 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25856 through 25981.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (25856 + i + 1) *
      refinedSplineSample (66557 - (25856 + i) + 1)) = 46444976426634718067349683690354 := by
  have hc : boundaryPieceBlock 66557 25856 126 201 316 = 46444976426634718067349683690354 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25981. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 92167180353190862917490109769605 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25982 through 25983.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (25982 + i + 1) *
      refinedSplineSample (66557 - (25982 + i) + 1)) = 748645439528210973921926560327 := by
  have hc : boundaryPieceBlock 66557 25982 2 201 315 = 748645439528210973921926560327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 25983. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 92915825792719073891412036329932 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 25984 through 26109.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (25984 + i + 1) *
      refinedSplineSample (66557 - (25984 + i) + 1)) = 47879575778069371127735520029577 := by
  have hc : boundaryPieceBlock 66557 25984 126 202 315 = 47879575778069371127735520029577 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26109. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 140795401570788445019147556359509 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26110 through 26111.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (26110 + i + 1) *
      refinedSplineSample (66557 - (26110 + i) + 1)) = 771301067821603488578934995389 := by
  have hc : boundaryPieceBlock 66557 26110 2 202 314 = 771301067821603488578934995389 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26111. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 141566702638610048507726491354898 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26112 through 26237.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (26112 + i + 1) *
      refinedSplineSample (66557 - (26112 + i) + 1)) = 49299275520095769099361886452367 := by
  have hc : boundaryPieceBlock 66557 26112 126 203 314 = 49299275520095769099361886452367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26237. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 190865978158705817607088377807265 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26238 through 26239.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (26238 + i + 1) *
      refinedSplineSample (66557 - (26238 + i) + 1)) = 793712818556513125042320015765 := by
  have hc : boundaryPieceBlock 66557 26238 2 203 313 = 793712818556513125042320015765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26239. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 191659690977262330732130697823030 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26240 through 26365.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (26240 + i + 1) *
      refinedSplineSample (66557 - (26240 + i) + 1)) = 50703157912231568324021101459251 := by
  have hc : boundaryPieceBlock 66557 26240 126 204 313 = 50703157912231568324021101459251 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26365. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 242362848889493899056151799282281 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26366 through 26367.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (26366 + i + 1) *
      refinedSplineSample (66557 - (26366 + i) + 1)) = 815866605079257831759776526531 := by
  have hc : boundaryPieceBlock 66557 26366 2 204 312 = 815866605079257831759776526531 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26367. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 243178715494573156887911575808812 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26368 through 26493.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (26368 + i + 1) *
      refinedSplineSample (66557 - (26368 + i) + 1)) = 52090418711930236298976503548527 := by
  have hc : boundaryPieceBlock 66557 26368 126 205 312 = 52090418711930236298976503548527 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26493. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 295269134206503393186888079357339 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26494 through 26495.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (26494 + i + 1) *
      refinedSplineSample (66557 - (26494 + i) + 1)) = 837751065820481029685083968937 := by
  have hc : boundaryPieceBlock 66557 26494 2 205 311 = 837751065820481029685083968937 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26495. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 296106885272323874216573163326276 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26496 through 26621.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (26496 + i + 1) *
      refinedSplineSample (66557 - (26496 + i) + 1)) = 53460394821668120928066665062599 := by
  have hc : boundaryPieceBlock 66557 26496 126 206 311 = 53460394821668120928066665062599 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26621. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 349567280093991995144639828388875 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26622 through 26623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (26622 + i + 1) *
      refinedSplineSample (66557 - (26622 + i) + 1)) = 859356529443271318277875130203 := by
  have hc : boundaryPieceBlock 66557 26622 2 206 310 = 859356529443271318277875130203 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26623. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 350426636623435266462917703519078 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26624 through 26749.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (26624 + i + 1) *
      refinedSplineSample (66557 - (26624 + i) + 1)) = 54812572730718590878886802949400 := by
  have hc : boundaryPieceBlock 66557 26624 126 207 310 = 54812572730718590878886802949400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26749. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 405239209354153857341804506468478 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 26750 through 26751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (26750 + i + 1) *
      refinedSplineSample (66557 - (26750 + i) + 1)) = 880676387327736600448072231428 := by
  have hc : boundaryPieceBlock 66557 26750 2 207 309 = 880676387327736600448072231428 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 25728 through 26751. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 406119885741481593942252578699906 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 25728 through 26751.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_400 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (25728 + i + 1) *
      refinedSplineSample (66557 - (25728 + i) + 1)) = 406119885741481593942252578699906 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
