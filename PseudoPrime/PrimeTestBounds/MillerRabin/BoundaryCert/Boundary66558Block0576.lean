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
/-- Verify the signed convolution on indices 36992 through 37118.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 80229682820998583879219568052911 := by
  have hc : boundaryPieceBlock 66558 36992 127 288 229 = 80229682820998583879219568052911 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37119 through 37119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (37119 + i + 1) *
      refinedSplineSample (66558 - (37119 + i) + 1)) = 628185213341957428650925627371 := by
  have hc : boundaryPieceBlock 66558 37119 1 288 228 = 628185213341957428650925627371 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37119. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 80857868034340541307870493680282 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37120 through 37246.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (37120 + i + 1) *
      refinedSplineSample (66558 - (37120 + i) + 1)) = 79321263970768793278561444853895 := by
  have hc : boundaryPieceBlock 66558 37120 127 289 228 = 79321263970768793278561444853895 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37246. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 160179132005109334586431938534177 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37247 through 37247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (37247 + i + 1) *
      refinedSplineSample (66558 - (37247 + i) + 1)) = 620936624702314401152606082534 := by
  have hc : boundaryPieceBlock 66558 37247 1 289 227 = 620936624702314401152606082534 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37247. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 160800068629811648987584544616711 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37248 through 37374.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (37248 + i + 1) *
      refinedSplineSample (66558 - (37248 + i) + 1)) = 78388709655380733547587164022730 := by
  have hc : boundaryPieceBlock 66558 37248 127 290 227 = 78388709655380733547587164022730 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37374. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 239188778285192382535171708639441 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37375 through 37375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (37375 + i + 1) *
      refinedSplineSample (66558 - (37375 + i) + 1)) = 613500003806188165465514842569 := by
  have hc : boundaryPieceBlock 66558 37375 1 290 226 = 613500003806188165465514842569 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37375. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 239802278288998570700637223482010 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37376 through 37502.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (37376 + i + 1) *
      refinedSplineSample (66558 - (37376 + i) + 1)) = 77432537230522477219704728210562 := by
  have hc : boundaryPieceBlock 66558 37376 127 291 226 = 77432537230522477219704728210562 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37502. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 317234815519521047920341951692572 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37503 through 37503.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (37503 + i + 1) *
      refinedSplineSample (66558 - (37503 + i) + 1)) = 605879464042185285812239888888 := by
  have hc : boundaryPieceBlock 66558 37503 1 291 225 = 605879464042185285812239888888 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37503. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 317840694983563233206154191581460 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37504 through 37630.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (37504 + i + 1) *
      refinedSplineSample (66558 - (37504 + i) + 1)) = 76453257040448004244549676835651 := by
  have hc : boundaryPieceBlock 66558 37504 127 292 225 = 76453257040448004244549676835651 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37630. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 394293952024011237450703868417111 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37631 through 37631.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (37631 + i + 1) *
      refinedSplineSample (66558 - (37631 + i) + 1)) = 598078901363967519172609663480 := by
  have hc : boundaryPieceBlock 66558 37631 1 292 224 = 598078901363967519172609663480 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37631. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 394892030925375204969876478080591 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37632 through 37758.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (37632 + i + 1) *
      refinedSplineSample (66558 - (37632 + i) + 1)) = 75451347793447428435763842291144 := by
  have hc : boundaryPieceBlock 66558 37632 127 293 224 = 75451347793447428435763842291144 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37758. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 470343378718822633405640320371735 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37759 through 37759.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (37759 + i + 1) *
      refinedSplineSample (66558 - (37759 + i) + 1)) = 590101953242187144198267293107 := by
  have hc : boundaryPieceBlock 66558 37759 1 293 223 = 590101953242187144198267293107 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37759. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 470933480672064820549838587664842 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37760 through 37886.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (37760 + i + 1) *
      refinedSplineSample (66558 - (37760 + i) + 1)) = 74427254018996040419118433420649 := by
  have hc : boundaryPieceBlock 66558 37760 127 294 223 = 74427254018996040419118433420649 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37886. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 545360734691060860968957021085491 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37887 through 37887.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (37887 + i + 1) *
      refinedSplineSample (66558 - (37887 + i) + 1)) = 581951977030784202976705827048 := by
  have hc : boundaryPieceBlock 66558 37887 1 294 222 = 581951977030784202976705827048 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 37887. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 545942686668091645171933726912539 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 37888 through 38014.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (37888 + i + 1) *
      refinedSplineSample (66558 - (37888 + i) + 1)) = 73381381618185073049245226837389 := by
  have hc : boundaryPieceBlock 66558 37888 127 295 222 = 73381381618185073049245226837389 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38014. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 619324068286276718221178953749928 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 38015 through 38015.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (38015 + i + 1) *
      refinedSplineSample (66558 - (38015 + i) + 1)) = 573632004814892068444851962649 := by
  have hc : boundaryPieceBlock 66558 38015 1 295 221 = 573632004814892068444851962649 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 36992 through 38015. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 619897700291091610289623805712577 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 36992 through 38015.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_576 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (36992 + i + 1) *
      refinedSplineSample (66558 - (36992 + i) + 1)) = 619897700291091610289623805712577 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
