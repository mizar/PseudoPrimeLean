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
/-- Verify the signed convolution on indices 40064 through 40189.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 126, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 52090418711930236298976503548527 := by
  have hc : boundaryPieceBlock 66557 40064 126 312 205 = 52090418711930236298976503548527 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40190 through 40191.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 2, refinedSplineSample (40190 + i + 1) *
      refinedSplineSample (66557 - (40190 + i) + 1)) = 815866605079257831759776526531 := by
  have hc : boundaryPieceBlock 66557 40190 2 312 204 = 815866605079257831759776526531 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40191. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 52906285317009494130736280075058 := by
  rw [show (128 : ℕ) = 126 + 2 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40192 through 40317.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 126, refinedSplineSample (40192 + i + 1) *
      refinedSplineSample (66557 - (40192 + i) + 1)) = 50703157912231568324021101459251 := by
  have hc : boundaryPieceBlock 66557 40192 126 313 204 = 50703157912231568324021101459251 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40317. -/
private theorem through2 : (∑ i ∈ Finset.range 254, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 103609443229241062454757381534309 := by
  rw [show (254 : ℕ) = 128 + 126 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40318 through 40319.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 2, refinedSplineSample (40318 + i + 1) *
      refinedSplineSample (66557 - (40318 + i) + 1)) = 793712818556513125042320015765 := by
  have hc : boundaryPieceBlock 66557 40318 2 313 203 = 793712818556513125042320015765 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40319. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 104403156047797575579799701550074 := by
  rw [show (256 : ℕ) = 254 + 2 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40320 through 40445.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 126, refinedSplineSample (40320 + i + 1) *
      refinedSplineSample (66557 - (40320 + i) + 1)) = 49299275520095769099361886452367 := by
  have hc : boundaryPieceBlock 66557 40320 126 314 203 = 49299275520095769099361886452367 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40445. -/
private theorem through4 : (∑ i ∈ Finset.range 382, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 153702431567893344679161588002441 := by
  rw [show (382 : ℕ) = 256 + 126 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40446 through 40447.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 2, refinedSplineSample (40446 + i + 1) *
      refinedSplineSample (66557 - (40446 + i) + 1)) = 771301067821603488578934995389 := by
  have hc : boundaryPieceBlock 66557 40446 2 314 202 = 771301067821603488578934995389 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40447. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 154473732635714948167740522997830 := by
  rw [show (384 : ℕ) = 382 + 2 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40448 through 40573.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 126, refinedSplineSample (40448 + i + 1) *
      refinedSplineSample (66557 - (40448 + i) + 1)) = 47879575778069371127735520029577 := by
  have hc : boundaryPieceBlock 66557 40448 126 315 202 = 47879575778069371127735520029577 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40573. -/
private theorem through6 : (∑ i ∈ Finset.range 510, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 202353308413784319295476043027407 := by
  rw [show (510 : ℕ) = 384 + 126 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40574 through 40575.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 2, refinedSplineSample (40574 + i + 1) *
      refinedSplineSample (66557 - (40574 + i) + 1)) = 748645439528210973921926560327 := by
  have hc : boundaryPieceBlock 66557 40574 2 315 201 = 748645439528210973921926560327 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40575. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 203101953853312530269397969587734 := by
  rw [show (512 : ℕ) = 510 + 2 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40576 through 40701.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 126, refinedSplineSample (40576 + i + 1) *
      refinedSplineSample (66557 - (40576 + i) + 1)) = 46444976426634718067349683690354 := by
  have hc : boundaryPieceBlock 66557 40576 126 316 201 = 46444976426634718067349683690354 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40701. -/
private theorem through8 : (∑ i ∈ Finset.range 638, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 249546930279947248336747653278088 := by
  rw [show (638 : ℕ) = 512 + 126 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40702 through 40703.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 2, refinedSplineSample (40702 + i + 1) *
      refinedSplineSample (66557 - (40702 + i) + 1)) = 725760844597935583051893326956 := by
  have hc : boundaryPieceBlock 66557 40702 2 316 200 = 725760844597935583051893326956 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40703. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 250272691124545183919799546605044 := by
  rw [show (640 : ℕ) = 638 + 2 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40704 through 40829.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 126, refinedSplineSample (40704 + i + 1) *
      refinedSplineSample (66557 - (40704 + i) + 1)) = 44996443081958209267088532752295 := by
  have hc : boundaryPieceBlock 66557 40704 126 317 200 = 44996443081958209267088532752295 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40829. -/
private theorem through10 : (∑ i ∈ Finset.range 766, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 295269134206503393186888079357339 := by
  rw [show (766 : ℕ) = 640 + 126 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40830 through 40831.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 2, refinedSplineSample (40830 + i + 1) *
      refinedSplineSample (66557 - (40830 + i) + 1)) = 702663296864019899162980563000 := by
  have hc : boundaryPieceBlock 66557 40830 2 317 199 = 702663296864019899162980563000 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40831. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 295971797503367413086051059920339 := by
  rw [show (768 : ℕ) = 766 + 2 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40832 through 40957.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 126, refinedSplineSample (40832 + i + 1) *
      refinedSplineSample (66557 - (40832 + i) + 1)) = 43535099311784831997366894332358 := by
  have hc : boundaryPieceBlock 66557 40832 126 318 199 = 43535099311784831997366894332358 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40957. -/
private theorem through12 : (∑ i ∈ Finset.range 894, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 339506896815152245083417954252697 := by
  rw [show (894 : ℕ) = 768 + 126 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40958 through 40959.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 2, refinedSplineSample (40958 + i + 1) *
      refinedSplineSample (66557 - (40958 + i) + 1)) = 679372725803545929489067037761 := by
  have hc : boundaryPieceBlock 66557 40958 2 318 198 = 679372725803545929489067037761 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 40959. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 340186269540955791012907021290458 := by
  rw [show (896 : ℕ) = 894 + 2 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 126 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 40960 through 41085.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 126, refinedSplineSample (40960 + i + 1) *
      refinedSplineSample (66557 - (40960 + i) + 1)) = 42062344973963004736227625684620 := by
  have hc : boundaryPieceBlock 66557 40960 126 319 198 = 42062344973963004736227625684620 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 41085. -/
private theorem through14 : (∑ i ∈ Finset.range 1022, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 382248614514918795749134646975078 := by
  rw [show (1022 : ℕ) = 896 + 126 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 2 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 41086 through 41087.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 2, refinedSplineSample (41086 + i + 1) *
      refinedSplineSample (66557 - (41086 + i) + 1)) = 655913392907474802873476353233 := by
  have hc : boundaryPieceBlock 66557 41086 2 319 197 = 655913392907474802873476353233 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 40064 through 41087. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 382904527907826270552008123328311 := by
  rw [show (1024 : ℕ) = 1022 + 2 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66557 on indices 40064 through 41087.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66557_block_624 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (40064 + i + 1) *
      refinedSplineSample (66557 - (40064 + i) + 1)) = 382904527907826270552008123328311 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
