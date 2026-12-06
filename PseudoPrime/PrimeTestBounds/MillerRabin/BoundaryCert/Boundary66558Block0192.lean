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
/-- Verify the signed convolution on indices 12416 through 12542.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 12979536366576324268207977512 := by
  have hc : boundaryPieceBlock 66558 12416 127 96 421 = 12979536366576324268207977512 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12543 through 12543.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (12543 + i + 1) *
      refinedSplineSample (66558 - (12543 + i) + 1)) = 105311197015519871849306197 := by
  have hc : boundaryPieceBlock 66558 12543 1 96 420 = 105311197015519871849306197 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12543. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 13084847563591844140057283709 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12544 through 12670.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (12544 + i + 1) *
      refinedSplineSample (66558 - (12544 + i) + 1)) = 13600725151557758722297064781 := by
  have hc : boundaryPieceBlock 66558 12544 127 97 420 = 13600725151557758722297064781 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12670. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 26685572715149602862354348490 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12671 through 12671.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (12671 + i + 1) *
      refinedSplineSample (66558 - (12671 + i) + 1)) = 108145206735071322735485350 := by
  have hc : boundaryPieceBlock 66558 12671 1 97 419 = 108145206735071322735485350 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12671. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 26793717921884674185089833840 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12672 through 12798.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (12672 + i + 1) *
      refinedSplineSample (66558 - (12672 + i) + 1)) = 13668576622738133618107735277 := by
  have hc : boundaryPieceBlock 66558 12672 127 98 419 = 13668576622738133618107735277 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12798. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 40462294544622807803197569117 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12799 through 12799.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (12799 + i + 1) *
      refinedSplineSample (66558 - (12799 + i) + 1)) = 106279207054905612842320206 := by
  have hc : boundaryPieceBlock 66558 12799 1 98 418 = 106279207054905612842320206 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12799. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 40568573751677713416039889323 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12800 through 12926.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (12800 + i + 1) *
      refinedSplineSample (66558 - (12800 + i) + 1)) = 13107934654649987009423301576 := by
  have hc : boundaryPieceBlock 66558 12800 127 99 418 = 13107934654649987009423301576 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12926. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 53676508406327700425463190899 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12927 through 12927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (12927 + i + 1) *
      refinedSplineSample (66558 - (12927 + i) + 1)) = 99243654073941205020766284 := by
  have hc : boundaryPieceBlock 66558 12927 1 99 417 = 99243654073941205020766284 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 12927. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 53775752060401641630483957183 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 12928 through 13054.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (12928 + i + 1) *
      refinedSplineSample (66558 - (12928 + i) + 1)) = 11863372782020626248708694292 := by
  have hc : boundaryPieceBlock 66558 12928 127 100 417 = 11863372782020626248708694292 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13054. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 65639124842422267879192651475 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13055 through 13055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (13055 + i + 1) *
      refinedSplineSample (66558 - (13055 + i) + 1)) = 86642809326373879077666346 := by
  have hc : boundaryPieceBlock 66558 13055 1 100 416 = 86642809326373879077666346 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13055. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 65725767651748641758270317821 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13056 through 13182.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (13056 + i + 1) *
      refinedSplineSample (66558 - (13056 + i) + 1)) = 9903618586904074678217460316 := by
  have hc : boundaryPieceBlock 66558 13056 127 101 416 = 9903618586904074678217460316 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13182. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 75629386238652716436487778137 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13183 through 13183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (13183 + i + 1) *
      refinedSplineSample (66558 - (13183 + i) + 1)) = 68437494714796643863046032 := by
  have hc : boundaryPieceBlock 66558 13183 1 101 415 = 68437494714796643863046032 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13183. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 75697823733367513080350824169 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13184 through 13310.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (13184 + i + 1) *
      refinedSplineSample (66558 - (13184 + i) + 1)) = 7270960094817104972908802467 := by
  have hc : boundaryPieceBlock 66558 13184 127 102 415 = 7270960094817104972908802467 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13310. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 82968783828184618053259626636 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13311 through 13311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (13311 + i + 1) *
      refinedSplineSample (66558 - (13311 + i) + 1)) = 45345843853716370440808325 := by
  have hc : boundaryPieceBlock 66558 13311 1 102 414 = 45345843853716370440808325 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13311. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 83014129672038334423700434961 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13312 through 13438.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (13312 + i + 1) *
      refinedSplineSample (66558 - (13312 + i) + 1)) = 4090005247345842564516656238 := by
  have hc : boundaryPieceBlock 66558 13312 127 103 414 = 4090005247345842564516656238 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13438. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 87104134919384176988217091199 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 13439 through 13439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (13439 + i + 1) *
      refinedSplineSample (66558 - (13439 + i) + 1)) = 18582935533074820015286076 := by
  have hc : boundaryPieceBlock 66558 13439 1 103 413 = 18582935533074820015286076 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 12416 through 13439. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 87122717854917251808232377275 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 12416 through 13439.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_192 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (12416 + i + 1) *
      refinedSplineSample (66558 - (12416 + i) + 1)) = 87122717854917251808232377275 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
