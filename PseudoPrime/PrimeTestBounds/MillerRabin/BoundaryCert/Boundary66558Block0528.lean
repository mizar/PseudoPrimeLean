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
/-- Verify the signed convolution on indices 33920 through 34046.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 93521350979903453243839083277486 := by
  have hc : boundaryPieceBlock 66558 33920 127 264 253 = 93521350979903453243839083277486 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34047 through 34047.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (34047 + i + 1) *
      refinedSplineSample (66558 - (34047 + i) + 1)) = 735657812146938521993946095484 := by
  have hc : boundaryPieceBlock 66558 34047 1 264 252 = 735657812146938521993946095484 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34047. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 94257008792050391765833029372970 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34048 through 34174.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (34048 + i + 1) *
      refinedSplineSample (66558 - (34048 + i) + 1)) = 93324917006751600061451654995843 := by
  have hc : boundaryPieceBlock 66558 34048 127 265 252 = 93324917006751600061451654995843 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34174. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 187581925798801991827284684368813 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34175 through 34175.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (34175 + i + 1) *
      refinedSplineSample (66558 - (34175 + i) + 1)) = 733982918898146693434738588212 := by
  have hc : boundaryPieceBlock 66558 34175 1 265 251 = 733982918898146693434738588212 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34175. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 188315908717700138520719422957025 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34176 through 34302.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (34176 + i + 1) *
      refinedSplineSample (66558 - (34176 + i) + 1)) = 93095967083453754638995427330645 := by
  have hc : boundaryPieceBlock 66558 34176 127 266 251 = 93095967083453754638995427330645 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34302. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 281411875801153893159714850287670 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34303 through 34303.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (34303 + i + 1) *
      refinedSplineSample (66558 - (34303 + i) + 1)) = 732052488046247989403764497120 := by
  have hc : boundaryPieceBlock 66558 34303 1 266 250 = 732052488046247989403764497120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34303. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 282143928289200141149118614784790 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34304 through 34430.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (34304 + i + 1) *
      refinedSplineSample (66558 - (34304 + i) + 1)) = 92834648701781696915927921703124 := by
  have hc : boundaryPieceBlock 66558 34304 127 267 250 = 92834648701781696915927921703124 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34430. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 374978576990981838065046536487914 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34431 through 34431.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (34431 + i + 1) *
      refinedSplineSample (66558 - (34431 + i) + 1)) = 729867834259141471910408017080 := by
  have hc : boundaryPieceBlock 66558 34431 1 267 249 = 729867834259141471910408017080 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34431. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 375708444825240979536956944504994 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34432 through 34558.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (34432 + i + 1) *
      refinedSplineSample (66558 - (34432 + i) + 1)) = 92541087987355493671014596589914 := by
  have hc : boundaryPieceBlock 66558 34432 127 268 249 = 92541087987355493671014596589914 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34558. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 468249532812596473207971541094908 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34559 through 34559.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (34559 + i + 1) *
      refinedSplineSample (66558 - (34559 + i) + 1)) = 727429613524322676275639020716 := by
  have hc : boundaryPieceBlock 66558 34559 1 268 248 = 727429613524322676275639020716 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34559. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 468976962426120795884247180115624 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34560 through 34686.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (34560 + i + 1) *
      refinedSplineSample (66558 - (34560 + i) + 1)) = 92215377662422307546194599169325 := by
  have hc : boundaryPieceBlock 66558 34560 127 269 248 = 92215377662422307546194599169325 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34686. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 561192340088543103430441779284949 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34687 through 34687.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (34687 + i + 1) *
      refinedSplineSample (66558 - (34687 + i) + 1)) = 724738705565320498076699124268 := by
  have hc : boundaryPieceBlock 66558 34687 1 269 247 = 724738705565320498076699124268 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34687. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 561917078794108423928518478409217 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34688 through 34814.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (34688 + i + 1) *
      refinedSplineSample (66558 - (34688 + i) + 1)) = 91857645747352907101240708357639 := by
  have hc : boundaryPieceBlock 66558 34688 127 270 247 = 91857645747352907101240708357639 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34814. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 653774724541461331029759186766856 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34815 through 34815.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (34815 + i + 1) *
      refinedSplineSample (66558 - (34815 + i) + 1)) = 721796226134911679622720440880 := by
  have hc : boundaryPieceBlock 66558 34815 1 270 246 = 721796226134911679622720440880 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34815. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 654496520767596242709381907207736 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34816 through 34942.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (34816 + i + 1) *
      refinedSplineSample (66558 - (34816 + i) + 1)) = 91468032881456872932917320739147 := by
  have hc : boundaryPieceBlock 66558 34816 127 271 246 = 91468032881456872932917320739147 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34942. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 745964553649053115642299227946883 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 34943 through 34943.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (34943 + i + 1) *
      refinedSplineSample (66558 - (34943 + i) + 1)) = 718603276295797062717279286400 := by
  have hc : boundaryPieceBlock 66558 34943 1 271 245 = 718603276295797062717279286400 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 33920 through 34943. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 746683156925348912705016507233283 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 33920 through 34943.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_528 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (33920 + i + 1) *
      refinedSplineSample (66558 - (33920 + i) + 1)) = 746683156925348912705016507233283 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
