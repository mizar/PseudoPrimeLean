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
/-- Verify the signed convolution on indices 47232 through 47358.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -1245396886652459178408142140691 := by
  have hc : boundaryPieceBlock 66558 47232 127 368 149 = -1245396886652459178408142140691 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47359 through 47359.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (47359 + i + 1) *
      refinedSplineSample (66558 - (47359 + i) + 1)) = -9661168486302432382526170872 := by
  have hc : boundaryPieceBlock 66558 47359 1 368 148 = -9661168486302432382526170872 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47359. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -1255058055138761610790668311563 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47360 through 47486.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (47360 + i + 1) *
      refinedSplineSample (66558 - (47360 + i) + 1)) = -1202813102806516165300488183847 := by
  have hc : boundaryPieceBlock 66558 47360 127 369 148 = -1202813102806516165300488183847 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47486. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -2457871157945277776091156495410 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47487 through 47487.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (47487 + i + 1) *
      refinedSplineSample (66558 - (47487 + i) + 1)) = -9259735977304224465046295120 := by
  have hc : boundaryPieceBlock 66558 47487 1 369 147 = -9259735977304224465046295120 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47487. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -2467130893922582000556202790530 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47488 through 47614.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (47488 + i + 1) *
      refinedSplineSample (66558 - (47488 + i) + 1)) = -1144315146585000053047179493488 := by
  have hc : boundaryPieceBlock 66558 47488 127 370 147 = -1144315146585000053047179493488 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47614. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -3611446040507582053603382284018 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47615 through 47615.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (47615 + i + 1) *
      refinedSplineSample (66558 - (47615 + i) + 1)) = -8743430646545777813426488602 := by
  have hc : boundaryPieceBlock 66558 47615 1 370 146 = -8743430646545777813426488602 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47615. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -3620189471154127831416808772620 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47616 through 47742.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (47616 + i + 1) *
      refinedSplineSample (66558 - (47616 + i) + 1)) = -1072543848761619149756479963280 := by
  have hc : boundaryPieceBlock 66558 47616 127 371 146 = -1072543848761619149756479963280 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47742. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -4692733319915746981173288735900 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47743 through 47743.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (47743 + i + 1) *
      refinedSplineSample (66558 - (47743 + i) + 1)) = -8132908951953335953016676418 := by
  have hc : boundaryPieceBlock 66558 47743 1 371 145 = -8132908951953335953016676418 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47743. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -4700866228867700317126305412318 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47744 through 47870.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (47744 + i + 1) *
      refinedSplineSample (66558 - (47744 + i) + 1)) = -990094549071385264646955013398 := by
  have hc : boundaryPieceBlock 66558 47744 127 372 145 = -990094549071385264646955013398 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47870. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -5690960777939085581773260425716 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47871 through 47871.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (47871 + i + 1) *
      refinedSplineSample (66558 - (47871 + i) + 1)) = -7448352619307806579260168175 := by
  have hc : boundaryPieceBlock 66558 47871 1 372 144 = -7448352619307806579260168175 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47871. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -5698409130558393388352520593891 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47872 through 47998.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (47872 + i + 1) *
      refinedSplineSample (66558 - (47872 + i) + 1)) = -899493012272196756727404983989 := by
  have hc : boundaryPieceBlock 66558 47872 127 373 144 = -899493012272196756727404983989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47998. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -6597902142830590145079925577880 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 47999 through 47999.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (47999 + i + 1) *
      refinedSplineSample (66558 - (47999 + i) + 1)) = -6709304065976525086756500060 := by
  have hc : boundaryPieceBlock 66558 47999 1 373 143 = -6709304065976525086756500060 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 47999. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -6604611446896566670166682077940 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48000 through 48126.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (48000 + i + 1) *
      refinedSplineSample (66558 - (48000 + i) + 1)) = -803157000601638938128990476118 := by
  have hc : boundaryPieceBlock 66558 48000 127 374 143 = -803157000601638938128990476118 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48126. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -7407768447498205608295672554058 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48127 through 48127.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (48127 + i + 1) *
      refinedSplineSample (66558 - (48127 + i) + 1)) = -5934220713524336558172877216 := by
  have hc : boundaryPieceBlock 66558 48127 1 374 142 = -5934220713524336558172877216 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48127. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -7413702668211729944853845431274 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48128 through 48254.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (48128 + i + 1) *
      refinedSplineSample (66558 - (48128 + i) + 1)) = -703333198668469329913897608242 := by
  have hc : boundaryPieceBlock 66558 48128 127 375 142 = -703333198668469329913897608242 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48254. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -8117035866880199274767743039516 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 48255 through 48255.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (48255 + i + 1) *
      refinedSplineSample (66558 - (48255 + i) + 1)) = -5140035889617503451368776572 := by
  have hc : boundaryPieceBlock 66558 48255 1 375 141 = -5140035889617503451368776572 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 47232 through 48255. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -8122175902769816778219111816088 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 47232 through 48255.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_736 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (47232 + i + 1) *
      refinedSplineSample (66558 - (47232 + i) + 1)) = -8122175902769816778219111816088 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
