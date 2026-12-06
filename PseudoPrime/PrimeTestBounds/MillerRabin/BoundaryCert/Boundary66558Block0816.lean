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
/-- Verify the signed convolution on indices 52352 through 52478.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row0 : (∑ i ∈ Finset.range 127, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -12092326715295681456318253589 := by
  have hc : boundaryPieceBlock 66558 52352 127 408 109 = -12092326715295681456318253589 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52479 through 52479.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row1 : (∑ i ∈ Finset.range 1, refinedSplineSample (52479 + i + 1) *
      refinedSplineSample (66558 - (52479 + i) + 1)) = -94945942166692278293292393 := by
  have hc : boundaryPieceBlock 66558 52479 1 408 108 = -94945942166692278293292393 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52479. -/
private theorem through1 : (∑ i ∈ Finset.range 128, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -12187272657462373734611545982 := by
  rw [show (128 : ℕ) = 127 + 1 from rfl,
    Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52480 through 52606.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row2 : (∑ i ∈ Finset.range 127, refinedSplineSample (52480 + i + 1) *
      refinedSplineSample (66558 - (52480 + i) + 1)) = -11497525485387315038766691726 := by
  have hc : boundaryPieceBlock 66558 52480 127 409 108 = -11497525485387315038766691726 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52606. -/
private theorem through2 : (∑ i ∈ Finset.range 255, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -23684798142849688773378237708 := by
  rw [show (255 : ℕ) = 128 + 127 from rfl,
    Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52607 through 52607.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row3 : (∑ i ∈ Finset.range 1, refinedSplineSample (52607 + i + 1) *
      refinedSplineSample (66558 - (52607 + i) + 1)) = -84301505343643626436939086 := by
  have hc : boundaryPieceBlock 66558 52607 1 409 107 = -84301505343643626436939086 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52607. -/
private theorem through3 : (∑ i ∈ Finset.range 256, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -23769099648193332399815176794 := by
  rw [show (256 : ℕ) = 255 + 1 from rfl,
    Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52608 through 52734.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row4 : (∑ i ∈ Finset.range 127, refinedSplineSample (52608 + i + 1) *
      refinedSplineSample (66558 - (52608 + i) + 1)) = -9526086709664665410678221166 := by
  have hc : boundaryPieceBlock 66558 52608 127 410 107 = -9526086709664665410678221166 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52734. -/
private theorem through4 : (∑ i ∈ Finset.range 383, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -33295186357857997810493397960 := by
  rw [show (383 : ℕ) = 256 + 127 from rfl,
    Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52735 through 52735.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row5 : (∑ i ∈ Finset.range 1, refinedSplineSample (52735 + i + 1) *
      refinedSplineSample (66558 - (52735 + i) + 1)) = -64453861733313235653216379 := by
  have hc : boundaryPieceBlock 66558 52735 1 410 106 = -64453861733313235653216379 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52735. -/
private theorem through5 : (∑ i ∈ Finset.range 384, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -33359640219591311046146614339 := by
  rw [show (384 : ℕ) = 383 + 1 from rfl,
    Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52736 through 52862.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row6 : (∑ i ∈ Finset.range 127, refinedSplineSample (52736 + i + 1) *
      refinedSplineSample (66558 - (52736 + i) + 1)) = -6599836651207074958050636520 := by
  have hc : boundaryPieceBlock 66558 52736 127 411 106 = -6599836651207074958050636520 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52862. -/
private theorem through6 : (∑ i ∈ Finset.range 511, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -39959476870798386004197250859 := by
  rw [show (511 : ℕ) = 384 + 127 from rfl,
    Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52863 through 52863.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row7 : (∑ i ∈ Finset.range 1, refinedSplineSample (52863 + i + 1) *
      refinedSplineSample (66558 - (52863 + i) + 1)) = -38753263129962909381448896 := by
  have hc : boundaryPieceBlock 66558 52863 1 411 105 = -38753263129962909381448896 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52863. -/
private theorem through7 : (∑ i ∈ Finset.range 512, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -39998230133928348913578699755 := by
  rw [show (512 : ℕ) = 511 + 1 from rfl,
    Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52864 through 52990.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row8 : (∑ i ∈ Finset.range 127, refinedSplineSample (52864 + i + 1) *
      refinedSplineSample (66558 - (52864 + i) + 1)) = -3125880999477543628495209989 := by
  have hc : boundaryPieceBlock 66558 52864 127 412 105 = -3125880999477543628495209989 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52990. -/
private theorem through8 : (∑ i ∈ Finset.range 639, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -43124111133405892542073909744 := by
  rw [show (639 : ℕ) = 512 + 127 from rfl,
    Finset.sum_range_add, through7]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row8]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52991 through 52991.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row9 : (∑ i ∈ Finset.range 1, refinedSplineSample (52991 + i + 1) *
      refinedSplineSample (66558 - (52991 + i) + 1)) = -10215148503404493615601152 := by
  have hc : boundaryPieceBlock 66558 52991 1 412 104 = -10215148503404493615601152 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 52991. -/
private theorem through9 : (∑ i ∈ Finset.range 640, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -43134326281909297035689510896 := by
  rw [show (640 : ℕ) = 639 + 1 from rfl,
    Finset.sum_range_add, through8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 52992 through 53118.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row10 : (∑ i ∈ Finset.range 127, refinedSplineSample (52992 + i + 1) *
      refinedSplineSample (66558 - (52992 + i) + 1)) = 540962995245561342769464171 := by
  have hc : boundaryPieceBlock 66558 52992 127 413 104 = 540962995245561342769464171 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53118. -/
private theorem through10 : (∑ i ∈ Finset.range 767, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -42593363286663735692920046725 := by
  rw [show (767 : ℕ) = 640 + 127 from rfl,
    Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53119 through 53119.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row11 : (∑ i ∈ Finset.range 1, refinedSplineSample (53119 + i + 1) *
      refinedSplineSample (66558 - (53119 + i) + 1)) = 18582935533074820015286076 := by
  have hc : boundaryPieceBlock 66558 53119 1 413 103 = 18582935533074820015286076 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53119. -/
private theorem through11 : (∑ i ∈ Finset.range 768, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -42574780351130660872904760649 := by
  rw [show (768 : ℕ) = 767 + 1 from rfl,
    Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53120 through 53246.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row12 : (∑ i ∈ Finset.range 127, refinedSplineSample (53120 + i + 1) *
      refinedSplineSample (66558 - (53120 + i) + 1)) = 4090005247345842564516656238 := by
  have hc : boundaryPieceBlock 66558 53120 127 414 103 = 4090005247345842564516656238 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53246. -/
private theorem through12 : (∑ i ∈ Finset.range 895, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -38484775103784818308388104411 := by
  rw [show (895 : ℕ) = 768 + 127 from rfl,
    Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53247 through 53247.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row13 : (∑ i ∈ Finset.range 1, refinedSplineSample (53247 + i + 1) *
      refinedSplineSample (66558 - (53247 + i) + 1)) = 45345843853716370440808325 := by
  have hc : boundaryPieceBlock 66558 53247 1 414 102 = 45345843853716370440808325 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53247. -/
private theorem through13 : (∑ i ∈ Finset.range 896, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -38439429259931101937947296086 := by
  rw [show (896 : ℕ) = 895 + 1 from rfl,
    Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- Reduction traverses 127 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53248 through 53374.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row14 : (∑ i ∈ Finset.range 127, refinedSplineSample (53248 + i + 1) *
      refinedSplineSample (66558 - (53248 + i) + 1)) = 7270960094817104972908802467 := by
  have hc : boundaryPieceBlock 66558 53248 127 415 102 = 7270960094817104972908802467 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53374. -/
private theorem through14 : (∑ i ∈ Finset.range 1023, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -31168469165113996965038493619 := by
  rw [show (1023 : ℕ) = 896 + 127 from rfl,
    Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- Reduction traverses 1 sample products with the piece indices fixed.
-- The recursion allowance covers the list traversal; the step limit bounds the check.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
/-- Verify the signed convolution on indices 53375 through 53375.
Both factors remain in fixed cubic pieces, so the local checker can evaluate this part. -/
private theorem row15 : (∑ i ∈ Finset.range 1, refinedSplineSample (53375 + i + 1) *
      refinedSplineSample (66558 - (53375 + i) + 1)) = 68437494714796643863046032 := by
  have hc : boundaryPieceBlock 66558 53375 1 415 101 = 68437494714796643863046032 := by
    decide_cbv
  exact (boundary_piece_block_eq (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans hc

/-- Combine the certified subintervals from index 52352 through 53375. -/
private theorem through15 : (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -31100031670399200321175447587 := by
  rw [show (1024 : ℕ) = 1023 + 1 from rfl,
    Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact signed convolution for coefficient 66558 on indices 52352 through 53375.
The boundary certificate combines this interval with the other independent blocks. -/
theorem boundary_coeff_66558_block_816 :
    (∑ i ∈ Finset.range 1024, refinedSplineSample (52352 + i + 1) *
      refinedSplineSample (66558 - (52352 + i) + 1)) = -31100031670399200321175447587 :=
  through15

end
end PseudoPrime.PrimeTestBounds.MillerRabin.BoundaryCert
