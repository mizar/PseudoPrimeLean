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
/-- Verify the signed convolution on indices 58496 through 58622.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 595402699948221285648499237 := by
  have hc : boundaryPieceBlock 66558 58496 127 456 61 = 595402699948221285648499237 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58623 through 58623.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (58623 + i + 1) *
      refinedSplineSample (66558 - (58623 + i) + 1)) = 4885271960691727365551345 := by
  have hc : boundaryPieceBlock 66558 58623 1 456 60 = 4885271960691727365551345 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58623. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 600287971908913013014050582 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58624 through 58750.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (58624 + i + 1) *
      refinedSplineSample (66558 - (58624 + i) + 1)) = 593166815461828144376656171 := by
  have hc : boundaryPieceBlock 66558 58624 127 457 60 = 593166815461828144376656171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58750. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 1193454787370741157390706753 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58751 through 58751.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (58751 + i + 1) *
      refinedSplineSample (66558 - (58751 + i) + 1)) = 4383024439192806588996375 := by
  have hc : boundaryPieceBlock 66558 58751 1 457 59 = 4383024439192806588996375 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58751. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 1197837811809933963979703128 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58752 through 58878.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (58752 + i + 1) *
      refinedSplineSample (66558 - (58752 + i) + 1)) = 531020752515961757683045624 := by
  have hc : boundaryPieceBlock 66558 58752 127 458 59 = 531020752515961757683045624 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58878. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 1728858564325895721662748752 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58879 through 58879.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (58879 + i + 1) *
      refinedSplineSample (66558 - (58879 + i) + 1)) = 3955631204443837275143808 := by
  have hc : boundaryPieceBlock 66558 58879 1 458 58 = 3955631204443837275143808 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 58879. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 1732814195530339558937892560 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 58880 through 59006.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (58880 + i + 1) *
      refinedSplineSample (66558 - (58880 + i) + 1)) = 454691366781233287322448185 := by
  have hc : boundaryPieceBlock 66558 58880 127 459 58 = 454691366781233287322448185 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59006. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 2187505562311572846260340745 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59007 through 59007.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (59007 + i + 1) *
      refinedSplineSample (66558 - (59007 + i) + 1)) = 3183333106761754658711319 := by
  have hc : boundaryPieceBlock 66558 59007 1 459 57 = 3183333106761754658711319 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59007. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 2190688895418334600919052064 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59008 through 59134.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (59008 + i + 1) *
      refinedSplineSample (66558 - (59008 + i) + 1)) = 359342681266072313641230933 := by
  have hc : boundaryPieceBlock 66558 59008 127 460 57 = 359342681266072313641230933 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59134. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 2550031576684406914560282997 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59135 through 59135.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (59135 + i + 1) *
      refinedSplineSample (66558 - (59135 + i) + 1)) = 2490910080387753235710927 := by
  have hc : boundaryPieceBlock 66558 59135 1 460 56 = 2490910080387753235710927 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59135. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 2552522486764794667795993924 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59136 through 59262.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (59136 + i + 1) *
      refinedSplineSample (66558 - (59136 + i) + 1)) = 278915338566300859095671679 := by
  have hc : boundaryPieceBlock 66558 59136 127 461 56 = 278915338566300859095671679 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59262. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 2831437825331095526891665603 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59263 through 59263.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (59263 + i + 1) *
      refinedSplineSample (66558 - (59263 + i) + 1)) = 1898378973195933942345810 := by
  have hc : boundaryPieceBlock 66558 59263 1 461 55 = 1898378973195933942345810 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59263. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 2833336204304291460834011413 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59264 through 59390.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (59264 + i + 1) *
      refinedSplineSample (66558 - (59264 + i) + 1)) = 195482504932000563733990635 := by
  have hc : boundaryPieceBlock 66558 59264 127 462 55 = 195482504932000563733990635 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59390. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3028818709236292024568002048 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59391 through 59391.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (59391 + i + 1) *
      refinedSplineSample (66558 - (59391 + i) + 1)) = 1176149254140958753712797 := by
  have hc : boundaryPieceBlock 66558 59391 1 462 54 = 1176149254140958753712797 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59391. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3029994858490432983321714845 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59392 through 59518.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (59392 + i + 1) *
      refinedSplineSample (66558 - (59392 + i) + 1)) = 107713702962651483649197095 := by
  have hc : boundaryPieceBlock 66558 59392 127 463 54 = 107713702962651483649197095 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59518. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3137708561453084466970911940 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 59519 through 59519.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (59519 + i + 1) *
      refinedSplineSample (66558 - (59519 + i) + 1)) = 532121882210880025316448 := by
  have hc : boundaryPieceBlock 66558 59519 1 463 53 = 532121882210880025316448 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 58496 through 59519. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3138240683335295346996228388 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 58496 through 59519.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_912 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (58496 + i + 1) *
      refinedSplineSample (66558 - (58496 + i) + 1)) = 3138240683335295346996228388 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
