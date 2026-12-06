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
/-- Verify the signed convolution on indices 28800 through 28926.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 75451347793447428435763842291144 := by
  have hc : boundaryPieceBlock 66558 28800 127 224 293 = 75451347793447428435763842291144 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28927 through 28927.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (28927 + i + 1) *
      refinedSplineSample (66558 - (28927 + i) + 1)) = 598078901363967519172609663480 := by
  have hc : boundaryPieceBlock 66558 28927 1 224 292 = 598078901363967519172609663480 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 28927. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 76049426694811395954936451954624 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 28928 through 29054.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (28928 + i + 1) *
      refinedSplineSample (66558 - (28928 + i) + 1)) = 76453257040448004244549676835651 := by
  have hc : boundaryPieceBlock 66558 28928 127 225 292 = 76453257040448004244549676835651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29054. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 152502683735259400199486128790275 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29055 through 29055.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (29055 + i + 1) *
      refinedSplineSample (66558 - (29055 + i) + 1)) = 605879464042185285812239888888 := by
  have hc : boundaryPieceBlock 66558 29055 1 225 291 = 605879464042185285812239888888 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29055. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 153108563199301585485298368679163 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29056 through 29182.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (29056 + i + 1) *
      refinedSplineSample (66558 - (29056 + i) + 1)) = 77432537230522477219704728210562 := by
  have hc : boundaryPieceBlock 66558 29056 127 226 291 = 77432537230522477219704728210562 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29182. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 230541100429824062705003096889725 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29183 through 29183.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (29183 + i + 1) *
      refinedSplineSample (66558 - (29183 + i) + 1)) = 613500003806188165465514842569 := by
  have hc : boundaryPieceBlock 66558 29183 1 226 290 = 613500003806188165465514842569 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29183. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 231154600433630250870468611732294 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29184 through 29310.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (29184 + i + 1) *
      refinedSplineSample (66558 - (29184 + i) + 1)) = 78388709655380733547587164022730 := by
  have hc : boundaryPieceBlock 66558 29184 127 227 290 = 78388709655380733547587164022730 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29310. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 309543310089010984418055775755024 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29311 through 29311.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (29311 + i + 1) *
      refinedSplineSample (66558 - (29311 + i) + 1)) = 620936624702314401152606082534 := by
  have hc : boundaryPieceBlock 66558 29311 1 227 289 = 620936624702314401152606082534 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29311. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 310164246713713298819208381837558 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29312 through 29438.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (29312 + i + 1) *
      refinedSplineSample (66558 - (29312 + i) + 1)) = 79321263970768793278561444853895 := by
  have hc : boundaryPieceBlock 66558 29312 127 228 289 = 79321263970768793278561444853895 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29438. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 389485510684482092097769826691453 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29439 through 29439.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (29439 + i + 1) *
      refinedSplineSample (66558 - (29439 + i) + 1)) = 628185213341957428650925627371 := by
  have hc : boundaryPieceBlock 66558 29439 1 228 288 = 628185213341957428650925627371 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29439. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 390113695897824049526420752318824 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29440 through 29566.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (29440 + i + 1) *
      refinedSplineSample (66558 - (29440 + i) + 1)) = 80229682820998583879219568052911 := by
  have hc : boundaryPieceBlock 66558 29440 127 229 288 = 80229682820998583879219568052911 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29566. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 470343378718822633405640320371735 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29567 through 29567.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (29567 + i + 1) *
      refinedSplineSample (66558 - (29567 + i) + 1)) = 635241728410658979687150013457 := by
  have hc : boundaryPieceBlock 66558 29567 1 229 287 = 635241728410658979687150013457 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29567. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 470978620447233292385327470385192 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29568 through 29694.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (29568 + i + 1) *
      refinedSplineSample (66558 - (29568 + i) + 1)) = 81113434442416301913294274261651 := by
  have hc : boundaryPieceBlock 66558 29568 127 230 287 = 81113434442416301913294274261651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29694. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 552092054889649594298621744646843 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29695 through 29695.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (29695 + i + 1) *
      refinedSplineSample (66558 - (29695 + i) + 1)) = 642101815878104637045572093010 := by
  have hc : boundaryPieceBlock 66558 29695 1 230 286 = 642101815878104637045572093010 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29695. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 552734156705527698935667316739853 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29696 through 29822.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (29696 + i + 1) *
      refinedSplineSample (66558 - (29696 + i) + 1)) = 81971952973915011442280243148362 := by
  have hc : boundaryPieceBlock 66558 29696 127 231 286 = 81971952973915011442280243148362 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29822. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 634706109679442710377947559888215 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 29823 through 29823.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (29823 + i + 1) *
      refinedSplineSample (66558 - (29823 + i) + 1)) = 648760951245013723981473846428 := by
  have hc : boundaryPieceBlock 66558 29823 1 231 285 = 648760951245013723981473846428 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 28800 through 29823. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 635354870630687724101929033734643 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 28800 through 29823.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_448 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (28800 + i + 1) *
      refinedSplineSample (66558 - (28800 + i) + 1)) = 635354870630687724101929033734643 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
